use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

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

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokenKind {
    Word(String),
    Attr(String),
    Monus,
    SetOption(String),
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b'#'
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b'\''
}

/// Strip Lean 4 line comments (`--`), nested block comments (`/- ... -/`), and string/char literals,
/// emitting a linear token stream so modifier prefixes or `;` chaining cannot hide forbidden constructs.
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
            let mut depth = 1usize;
            i += 2;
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
            continue;
        }

        // String literal `"..."`
        if bytes[i] == b'"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                let next_c = source[i..].chars().next().unwrap_or('\0');
                i += next_c.len_utf8();
            }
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

        // Identifiers / `#`-commands
        if ch.is_ascii() && is_ident_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let word = &source[start..i];
            if word == "set_option" {
                let rest_start = i;
                while i < len && bytes[i] != b'\n' && bytes[i] != b';' {
                    i += 1;
                }
                tokens.push(TokenKind::SetOption(
                    source[rest_start..i].trim().to_string(),
                ));
            } else {
                tokens.push(TokenKind::Word(word.to_string()));
            }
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

/// Out-of-process comment-aware static Lean 4 source gate.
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

    for tok in tokens {
        match tok {
            TokenKind::Monus => {
                violations_set.insert("nat_monus_operator".to_string());
            }
            TokenKind::Attr(inner) => {
                if contains_word(&inner, "extern") {
                    violations_set.insert("extern_ffi".to_string());
                }
                if contains_word(&inner, "implemented_by") {
                    violations_set.insert("implemented_by_override".to_string());
                }
                if contains_word(&inner, "csimp") {
                    violations_set.insert("csimp_override".to_string());
                }
            }
            TokenKind::SetOption(opt) => {
                if opt.contains("debug.skipKernelTC") {
                    violations_set.insert("skip_kernel_tc_option".to_string());
                }
                if opt.contains("leancert.trust") && opt.contains("native") {
                    violations_set.insert("leancert_native_trust".to_string());
                }
            }
            TokenKind::Word(w) => match w.as_str() {
                "#eval" => {
                    violations_set.insert("eval_command".to_string());
                }
                "#reduce" => {
                    violations_set.insert("reduce_command".to_string());
                }
                "initialize" | "builtin_initialize" => {
                    violations_set.insert("initialize_hook".to_string());
                }
                "sorry" if !policy.allow_axioms_decl => {
                    violations_set.insert("sorry_placeholder".to_string());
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
                "opaque" if policy.forbid_opaque => {
                    violations_set.insert("opaque_decl".to_string());
                }
                "unsafe" => {
                    violations_set.insert("unsafe_decl".to_string());
                }
                "macro" | "macro_rules" | "syntax" | "elab" | "elab_rules" => {
                    violations_set.insert("macro_hijack".to_string());
                }
                "notation" | "infixl" | "infixr" | "prefix" | "postfix" => {
                    violations_set.insert("notation_hijack".to_string());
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_all_forbidden_constructs_including_nested_comments_and_modifiers() {
        let clean = "import Drypoint.Challenge\n/- outer /- sorry -/ outer -/\n\
                     theorem ok : (1 : Int) + 1 = 2 := by decide -- #eval sorry";
        let res = audit_solution_source(clean, MAX_LEAN_TOKENS, false);
        assert!(
            res.passed,
            "expected clean source, got {:?}",
            res.violations
        );

        for snippet in [
            "#eval IO.println 1",
            "#reduce 1 + 1",
            "initialize foo : Unit := pure ()",
            "builtin_initialize bar : Unit := pure ()",
            "@[extern \"bad\"] opaque bad : UInt8",
            "@[implemented_by badImpl] def f : Nat := 1",
            "@[csimp] theorem bad_csimp : True := trivial",
            "theorem x : True := by sorry",
            "private axiom evil : False",
            "namespace Foo; axiom evil2 : False",
            "theorem y : True := by native_decide",
            "example : 1 ∸ 2 = 0 := rfl",
            "example := Nat.sub 3 2",
            "unsafe def boom : Unit := ()",
            "set_option debug.skipKernelTC true",
            "set_option leancert.trust \"native\"",
            "local macro \"hi\" : term => `(1)",
            "/- unterminated",
        ] {
            let bad = audit_solution_source(snippet, MAX_LEAN_TOKENS, false);
            assert!(!bad.passed, "should reject snippet: {snippet}");
        }
    }
}
