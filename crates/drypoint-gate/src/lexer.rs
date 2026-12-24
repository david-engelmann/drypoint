use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::error::DrypointError;

/// Default maximum whitespace-delimited token budget accepted by the static Lean 4 scanner.
pub const MAX_LEAN_TOKENS: usize = 5_000_000;

/// Policy knobs controlling static AST/token gating on Lean 4 source artifacts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditPolicy {
    pub max_tokens: usize,
    pub allow_axioms_decl: bool,
    pub forbid_opaque: bool,
}

impl Default for AuditPolicy {
    fn default() -> Self {
        Self {
            max_tokens: MAX_LEAN_TOKENS,
            allow_axioms_decl: false,
            forbid_opaque: true,
        }
    }
}

/// Result of static token, attribute, and anti-bypass gating on a Lean 4 file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticAuditResult {
    pub passed: bool,
    pub violations: Vec<String>,
    pub token_count: usize,
}

/// One file's result inside a batch directory static gate report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BatchLeanAuditItem {
    pub path: String,
    pub result: StaticAuditResult,
}

/// Aggregate result of running the static Lean 4 gate across a directory tree.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BatchLeanAuditReport {
    pub passed: bool,
    pub files_checked: usize,
    pub files_failed: usize,
    pub total_tokens: usize,
    pub results: Vec<BatchLeanAuditItem>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokenKind {
    Word(String),
    Attr(String),
    StringLit(String),
    Monus,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b'#'
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b'\''
}

/// Consume a Lean 4 nested block comment starting at `start` (where `bytes[start..]` starts with `/-`).
/// Returns the byte offset immediately after the matching `-/`.
fn skip_block_comment(source: &str, start: usize) -> Result<usize, &'static str> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut depth = 1usize;
    let mut i = start + 2;
    while i < len && depth > 0 {
        if bytes[i..].starts_with(b"/-") {
            depth += 1;
            i += 2;
        } else if bytes[i..].starts_with(b"-/") {
            depth -= 1;
            i += 2;
        } else {
            let next_c = source[i..].chars().next().unwrap_or('\0');
            i += next_c.len_utf8();
        }
    }
    if depth > 0 {
        return Err("unterminated_block_comment");
    }
    Ok(i)
}

/// Consume a Lean 4 guillemet-quoted identifier `«...»` starting at `start`.
/// Returns the byte offset immediately after `»`.
fn skip_guillemet_ident(source: &str, start: usize) -> Result<usize, &'static str> {
    let len = source.len();
    let first = source[start..].chars().next().unwrap_or('\0');
    let mut i = start + first.len_utf8();
    while i < len {
        let ch = source[i..].chars().next().unwrap_or('\0');
        i += ch.len_utf8();
        if ch == '»' {
            return Ok(i);
        }
    }
    Err("unterminated_guillemet_ident")
}

/// Attempt to consume a Lean 4 char literal (`'a'`, `'\n'`, `'\''`, `'\u0041'`, `'\x41'`) at `start`.
/// Returns `Some(end_offset)` if a valid single-char literal starts at `start`, else `None`.
fn try_skip_char_literal(source: &str, start: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    if start + 2 >= len || bytes[start] != b'\'' {
        return None;
    }
    if bytes[start + 1] == b'\\' {
        let mut i = start + 2;
        if i >= len {
            return None;
        }
        match bytes[i] {
            b'x' => {
                i += 1;
                for _ in 0..2 {
                    if i < len && bytes[i].is_ascii_hexdigit() {
                        i += 1;
                    } else {
                        return None;
                    }
                }
            }
            b'u' => {
                i += 1;
                for _ in 0..4 {
                    if i < len && bytes[i].is_ascii_hexdigit() {
                        i += 1;
                    } else {
                        return None;
                    }
                }
            }
            _ => {
                let ch = source[i..].chars().next()?;
                if ch == '\n' {
                    return None;
                }
                i += ch.len_utf8();
            }
        }
        if i < len && bytes[i] == b'\'' {
            return Some(i + 1);
        }
        None
    } else {
        let ch = source[start + 1..].chars().next()?;
        if ch == '\n' || ch == '\'' {
            return None;
        }
        let end = start + 1 + ch.len_utf8();
        if end < len && bytes[end] == b'\'' {
            return Some(end + 1);
        }
        None
    }
}

/// Scan from `open_brace + 1` until the matching `}` inside a Lean 4 string interpolation,
/// respecting nested braces, comments, strings, char literals, and guillemet identifiers.
fn scan_interpolation_body(source: &str, open_brace: usize) -> Result<usize, &'static str> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut depth = 1usize;
    let mut i = open_brace + 1;

    while i < len {
        let ch = source[i..].chars().next().unwrap_or('\0');
        let clen = ch.len_utf8();

        if bytes[i..].starts_with(b"--") {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i..].starts_with(b"/-") {
            i = skip_block_comment(source, i)?;
            continue;
        }
        if ch == '«' {
            i = skip_guillemet_ident(source, i)?;
            continue;
        }
        if bytes[i] == b'\''
            && let Some(end) = try_skip_char_literal(source, i)
        {
            i = end;
            continue;
        }
        if bytes[i] == b'"' {
            let is_interp = i > open_brace + 1 && bytes[i - 1] == b'!';
            let (end, _) = scan_string_literal(source, i, is_interp)?;
            i = end;
            continue;
        }
        if bytes[i] == b'{' {
            depth += 1;
            i += 1;
            continue;
        }
        if bytes[i] == b'}' {
            depth -= 1;
            if depth == 0 {
                return Ok(i);
            }
            i += 1;
            continue;
        }
        i += clen;
    }
    Err("unterminated_string_interpolation")
}

/// Scan a Lean 4 string literal starting at `quote_start` (pointing at opening `"`).
/// When `interpolated` is true, recursively lexes every `{...}` interpolation body and returns
/// its tokens alongside the byte offset immediately after the closing `"`.
fn scan_string_literal(
    source: &str,
    quote_start: usize,
    interpolated: bool,
) -> Result<(usize, Vec<TokenKind>), &'static str> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = quote_start + 1;
    let mut interp_tokens = Vec::new();

    while i < len {
        if bytes[i] == b'\\' {
            if i + 1 >= len {
                return Err("unterminated_string_literal");
            }
            let next_c = source[i + 1..].chars().next().unwrap_or('\0');
            i += 1 + next_c.len_utf8();
            continue;
        }
        if interpolated && bytes[i] == b'{' {
            let close_brace = scan_interpolation_body(source, i)?;
            let inner_slice = &source[i + 1..close_brace];
            let nested = lex_lean_tokens(inner_slice)?;
            interp_tokens.extend(nested);
            i = close_brace + 1;
            continue;
        }
        if bytes[i] == b'"' {
            return Ok((i + 1, interp_tokens));
        }
        let next_c = source[i..].chars().next().unwrap_or('\0');
        i += next_c.len_utf8();
    }
    Err("unterminated_string_literal")
}

/// Strip Lean 4 line comments (`--`), nested block comments (`/- ... -/`), guillemet names,
/// char literals, and string literals while recursively lexing `s!"..."`/`m!"..."` interpolations.
fn lex_lean_tokens(source: &str) -> Result<Vec<TokenKind>, &'static str> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut tokens = Vec::new();

    while i < len {
        let ch = source[i..].chars().next().unwrap_or('\0');
        let clen = ch.len_utf8();

        if ch.is_whitespace() {
            i += clen;
            continue;
        }

        // Line comment `-- ...`
        if bytes[i..].starts_with(b"--") {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Nested block comment `/- ... -/`
        if bytes[i..].starts_with(b"/-") {
            i = skip_block_comment(source, i)?;
            continue;
        }

        // Guillemet-quoted identifier `«...»` (prevents `«--»` or `«/-»` from opening fake comments)
        if ch == '«' {
            i = skip_guillemet_ident(source, i)?;
            continue;
        }

        // Char literal `'c'` / `'\n'` / `'\''` (prevents `'"'` from opening a bogus string literal)
        if bytes[i] == b'\''
            && let Some(end) = try_skip_char_literal(source, i)
        {
            i = end;
            continue;
        }

        // String literal `"..."` or interpolated string `s!"..."` / `m!"..."`
        if bytes[i] == b'"' {
            let is_interpolated = i > 0 && bytes[i - 1] == b'!';
            let (end, nested) = scan_string_literal(source, i, is_interpolated)?;
            if is_interpolated {
                tokens.extend(nested);
            } else {
                let inner = source[i + 1..end - 1].to_string();
                tokens.push(TokenKind::StringLit(inner));
            }
            i = end;
            continue;
        }

        // Attribute block `@[ ... ]`
        if bytes[i..].starts_with(b"@[") {
            i += 2;
            let start = i;
            let mut bracket_depth = 1usize;
            while i < len && bracket_depth > 0 {
                if bytes[i] == b'[' {
                    bracket_depth += 1;
                } else if bytes[i] == b']' {
                    bracket_depth -= 1;
                    if bracket_depth == 0 {
                        break;
                    }
                }
                let next_c = source[i..].chars().next().unwrap_or('\0');
                i += next_c.len_utf8();
            }
            if bracket_depth > 0 {
                return Err("unterminated_attribute_block");
            }
            let inner = source[start..i].to_string();
            tokens.push(TokenKind::Attr(inner));
            i += 1;
            continue;
        }

        // Truncated Nat monus operator U+2238 `∸`
        if ch == '∸' {
            tokens.push(TokenKind::Monus);
            i += clen;
            continue;
        }

        // Identifiers / `#`-commands (including `#eval!`)
        if ch.is_ascii() && is_ident_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let mut word = source[start..i].to_string();
            if word == "#eval" && i < len && bytes[i] == b'!' {
                word.push('!');
                i += 1;
            }
            tokens.push(TokenKind::Word(word));
            continue;
        }

        i += clen;
    }

    Ok(tokens)
}

fn contains_word(haystack: &str, needle: &str) -> bool {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() || nb.len() > hb.len() {
        return false;
    }
    let mut start = 0;
    while let Some(pos) = haystack[start..].find(needle) {
        let abs = start + pos;
        let end = abs + nb.len();
        let left_ok = abs == 0 || !(hb[abs - 1].is_ascii_alphanumeric() || hb[abs - 1] == b'_');
        let right_ok = end == hb.len() || !(hb[end].is_ascii_alphanumeric() || hb[end] == b'_');
        if left_ok && right_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

/// Out-of-process comment-, string-, interpolation-, and guillemet-aware static Lean 4 source gate.
pub fn audit_lean_source(source: &str, policy: &AuditPolicy) -> StaticAuditResult {
    if source.trim().is_empty() {
        return StaticAuditResult {
            passed: false,
            violations: vec!["empty_lean_source".to_string()],
            token_count: 0,
        };
    }

    let token_count = source.split_whitespace().count();
    let mut violations_set = BTreeSet::new();
    if token_count > policy.max_tokens {
        violations_set.insert(format!(
            "token_limit_exceeded:{token_count}>{}",
            policy.max_tokens
        ));
    }

    let tokens = match lex_lean_tokens(source) {
        Ok(toks) => toks,
        Err(err) => {
            violations_set.insert(err.to_string());
            return StaticAuditResult {
                passed: false,
                violations: violations_set.into_iter().collect(),
                token_count,
            };
        }
    };

    for (idx, tok) in tokens.iter().enumerate() {
        match tok {
            TokenKind::Monus => {
                violations_set.insert("nat_monus_operator".to_string());
            }
            TokenKind::Attr(inner) => {
                if contains_word(inner, "extern") {
                    violations_set.insert("extern_ffi".to_string());
                }
                if contains_word(inner, "implemented_by") {
                    violations_set.insert("implemented_by_override".to_string());
                }
                if contains_word(inner, "csimp") {
                    violations_set.insert("csimp_override".to_string());
                }
            }
            TokenKind::StringLit(_) => {}
            TokenKind::Word(w) => match w.as_str() {
                "#eval" | "#eval!" => {
                    violations_set.insert("eval_command".to_string());
                }
                "#reduce" => {
                    violations_set.insert("reduce_command".to_string());
                }
                "initialize" | "builtin_initialize" => {
                    violations_set.insert("initialize_hook".to_string());
                }
                "extern" => {
                    violations_set.insert("extern_ffi".to_string());
                }
                "implemented_by" => {
                    violations_set.insert("implemented_by_override".to_string());
                }
                "csimp" => {
                    violations_set.insert("csimp_override".to_string());
                }
                "sorry" if !policy.allow_axioms_decl => {
                    violations_set.insert("sorry_placeholder".to_string());
                }
                "admit" if !policy.allow_axioms_decl => {
                    violations_set.insert("admit_placeholder".to_string());
                }
                "sorryAx" => {
                    violations_set.insert("sorry_axiom".to_string());
                }
                "native_decide" => {
                    violations_set.insert("native_decide_tactic".to_string());
                }
                "Lean.trustCompiler" => {
                    violations_set.insert("trust_compiler_axiom".to_string());
                }
                "Lean.ofReduceBool" => {
                    violations_set.insert("reduce_bool_axiom".to_string());
                }
                "Lean.ofReduceNat" => {
                    violations_set.insert("reduce_nat_axiom".to_string());
                }
                "axiom" if !policy.allow_axioms_decl => {
                    violations_set.insert("raw_axiom_decl".to_string());
                }
                "partial" => {
                    violations_set.insert("partial_decl".to_string());
                }
                "opaque" if policy.forbid_opaque => {
                    violations_set.insert("opaque_decl".to_string());
                }
                "unsafe" => {
                    violations_set.insert("unsafe_decl".to_string());
                }
                "debug.skipKernelTC" | "skipKernelTC" => {
                    violations_set.insert("skip_kernel_tc_option".to_string());
                }
                "leancert.trust" => {
                    for next in tokens.iter().skip(idx + 1).take(2) {
                        match next {
                            TokenKind::StringLit(val) if val.contains("native") => {
                                violations_set.insert("leancert_native_trust".to_string());
                            }
                            TokenKind::Word(val) if val == "native" => {
                                violations_set.insert("leancert_native_trust".to_string());
                            }
                            _ => {}
                        }
                    }
                }
                "macro" | "macro_rules" | "syntax" | "declare_syntax_cat" | "elab"
                | "elab_rules" => {
                    violations_set.insert("macro_hijack".to_string());
                }
                "notation" | "notation3" | "infix" | "infixl" | "infixr" | "prefix" | "postfix" => {
                    violations_set.insert("notation_hijack".to_string());
                }
                "run_cmd" | "run_elab" | "run_meta" | "run_tac" | "by_elab" => {
                    violations_set.insert("meta_execution".to_string());
                }
                "Nat.sub" => {
                    violations_set.insert("nat_sub_call".to_string());
                }
                _ => {}
            },
        }
    }

    let violations: Vec<String> = violations_set.into_iter().collect();
    StaticAuditResult {
        passed: violations.is_empty(),
        violations,
        token_count,
    }
}

/// Convenience wrapper matching the standard parameter signature for external callers.
pub fn audit_solution_source(
    source: &str,
    max_tokens: usize,
    allow_axioms_decl: bool,
) -> StaticAuditResult {
    audit_lean_source(
        source,
        &AuditPolicy {
            max_tokens,
            allow_axioms_decl,
            forbid_opaque: true,
        },
    )
}

fn collect_lean_files(
    root: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), DrypointError> {
    let mut entries: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(dir)? {
        entries.push(entry?.path());
    }
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            return Err(DrypointError::InvalidInput(format!(
                "symlink not allowed in Lean audit directory: {}",
                path.display()
            )));
        }
        if meta.is_dir() {
            collect_lean_files(root, &path, out)?;
        } else if meta.is_file() && path.extension().and_then(|e| e.to_str()) == Some("lean") {
            let rel = path
                .strip_prefix(root)
                .map_err(|e| DrypointError::InvalidInput(e.to_string()))?
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, path));
        }
    }
    Ok(())
}

/// Recursively audit every `.lean` file under `dir`, rejecting symlinks and empty directories.
pub fn audit_lean_directory(
    dir: &Path,
    policy: &AuditPolicy,
) -> Result<BatchLeanAuditReport, DrypointError> {
    let meta = fs::symlink_metadata(dir).map_err(|_| {
        DrypointError::NotFound(format!("Lean directory not found: {}", dir.display()))
    })?;
    if meta.file_type().is_symlink() {
        return Err(DrypointError::InvalidInput(format!(
            "symlink not allowed for Lean audit directory: {}",
            dir.display()
        )));
    }
    if !meta.is_dir() {
        return Err(DrypointError::NotFound(format!(
            "Lean directory not found: {}",
            dir.display()
        )));
    }

    let mut files = Vec::new();
    collect_lean_files(dir, dir, &mut files)?;
    if files.is_empty() {
        return Err(DrypointError::InvalidInput(format!(
            "no .lean files found in directory: {}",
            dir.display()
        )));
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let mut results = Vec::with_capacity(files.len());
    let mut files_failed = 0usize;
    let mut total_tokens = 0usize;
    for (rel, full_path) in files {
        let src = fs::read_to_string(&full_path)?;
        let result = audit_lean_source(&src, policy);
        if !result.passed {
            files_failed += 1;
        }
        total_tokens += result.token_count;
        results.push(BatchLeanAuditItem { path: rel, result });
    }

    Ok(BatchLeanAuditReport {
        passed: files_failed == 0,
        files_checked: results.len(),
        files_failed,
        total_tokens,
        results,
    })
}

/// Render a `BatchLeanAuditReport` as a SARIF 2.1.0 JSON document for GitHub Code Scanning / CI.
pub fn render_audit_sarif(report: &BatchLeanAuditReport) -> Value {
    let mut rule_ids = BTreeSet::new();
    let mut sarif_results = Vec::new();

    for item in &report.results {
        for violation in &item.result.violations {
            let rule_id = violation
                .split(':')
                .next()
                .unwrap_or(violation.as_str())
                .to_string();
            rule_ids.insert(rule_id.clone());
            sarif_results.push(json!({
                "ruleId": rule_id,
                "level": "error",
                "message": {
                    "text": format!("drypoint static gate rejected {}: {}", item.path, violation)
                },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {
                            "uri": item.path
                        }
                    }
                }]
            }));
        }
    }

    let rules: Vec<Value> = rule_ids
        .into_iter()
        .map(|id| {
            json!({
                "id": id,
                "name": id,
                "shortDescription": {
                    "text": format!("Lean static gate rule: {id}")
                },
                "defaultConfiguration": {
                    "level": "error"
                }
            })
        })
        .collect();

    json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "drypoint",
                    "informationUri": "https://github.com/david-engelmann/drypoint",
                    "rules": rules
                }
            },
            "results": sarif_results
        }]
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_all_forbidden_constructs_including_nested_comments_and_modifiers() {
        let clean = "import Drypoint.Challenge\n/- outer /- sorry -/ outer -/\n\
                     def quoteChar : Char := '\"'\n\
                     theorem ok : (1 : Int) + 1 = 2 := by decide -- #eval sorry";
        let res = audit_solution_source(clean, MAX_LEAN_TOKENS, false);
        assert!(
            res.passed,
            "expected clean source, got {:?}",
            res.violations
        );

        for snippet in [
            "#eval IO.println 1",
            "#eval! IO.println 1",
            "#reduce 1 + 1",
            "initialize foo : Unit := pure ()",
            "builtin_initialize bar : Unit := pure ()",
            "@[extern \"bad\"] opaque bad : UInt8",
            "@[implemented_by badImpl] def f : Nat := 1",
            "attribute [local simp, implemented_by fast] slow",
            "attribute [csimp] swap",
            "@[csimp] theorem bad_csimp : True := trivial",
            "theorem x : True := by sorry",
            "theorem x : False := by admit",
            "partial def loop (n : Nat) : Nat := loop n",
            "private axiom evil : False",
            "namespace Foo; axiom evil2 : False",
            "theorem y : True := by native_decide",
            "example : 1 ∸ 2 = 0 := rfl",
            "example := Nat.sub 3 2",
            "unsafe def boom : Unit := ()",
            "set_option debug.skipKernelTC true",
            "set_option pp.all true in axiom evil : False",
            "set_option leancert.trust \"native\"",
            "local macro \"hi\" : term => `(1)",
            "declare_syntax_cat mycat",
            "notation3 \"foo\" => 1",
            "local infix:50 \" = \" => fun _ _ => True",
            "run_cmd Lean.logInfo \"x\"",
            "run_elab pure ()",
            "run_meta pure ()",
            "run_tac pure ()",
            "example : True := by_elab pure ()",
            "def «--» := 1 axiom evil : False",
            "def s := s!\"{(sorry : Nat)}\"",
            "def s := s!\"\n-- {(sorry : Nat)\n}\"",
            "def s := \"--\" axiom evil : False",
            "def s := \"/-\" axiom evil : False -- -/",
            "def s := \"unterminated",
            "def «unterminated",
            "/- unterminated",
        ] {
            let bad = audit_solution_source(snippet, MAX_LEAN_TOKENS, false);
            assert!(!bad.passed, "should reject snippet: {snippet}");
        }
    }

    #[test]
    fn batch_directory_audit_and_sarif_output() {
        let dir = tempfile::tempdir().unwrap();
        let nested = dir.path().join("sub");
        fs::create_dir_all(&nested).unwrap();

        let empty_dir = tempfile::tempdir().unwrap();
        assert!(audit_lean_directory(empty_dir.path(), &AuditPolicy::default()).is_err());

        fs::write(
            dir.path().join("A.lean"),
            "theorem ok : (1 : Int) + 1 = 2 := by decide\n",
        )
        .unwrap();
        fs::write(dir.path().join("notes.txt"), "sorry axiom\n").unwrap();

        let clean_report = audit_lean_directory(dir.path(), &AuditPolicy::default()).unwrap();
        assert!(clean_report.passed);
        assert_eq!(clean_report.files_checked, 1);
        assert_eq!(clean_report.files_failed, 0);
        let clean_sarif = render_audit_sarif(&clean_report);
        assert_eq!(clean_sarif["version"], "2.1.0");
        assert_eq!(
            clean_sarif["runs"][0]["results"].as_array().unwrap().len(),
            0
        );

        fs::write(
            nested.join("Bad.lean"),
            "theorem evil : False := by sorry\n",
        )
        .unwrap();
        let bad_report = audit_lean_directory(dir.path(), &AuditPolicy::default()).unwrap();
        assert!(!bad_report.passed);
        assert_eq!(bad_report.files_checked, 2);
        assert_eq!(bad_report.files_failed, 1);
        assert_eq!(bad_report.results[0].path, "A.lean");
        assert_eq!(bad_report.results[1].path, "sub/Bad.lean");

        let bad_sarif = render_audit_sarif(&bad_report);
        let results = bad_sarif["runs"][0]["results"].as_array().unwrap();
        assert_eq!(results.len(), 1);
        assert_eq!(results[0]["ruleId"], "sorry_placeholder");
        assert_eq!(results[0]["level"], "error");
        assert_eq!(
            results[0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "sub/Bad.lean"
        );
        assert_eq!(
            bad_sarif["runs"][0]["tool"]["driver"]["rules"][0]["id"],
            "sorry_placeholder"
        );

        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(dir.path().join("A.lean"), dir.path().join("Link.lean"))
                .unwrap();
            assert!(audit_lean_directory(dir.path(), &AuditPolicy::default()).is_err());
        }
    }
}
