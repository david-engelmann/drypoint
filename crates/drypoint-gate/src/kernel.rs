use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::attestation::blake3_hex;
use crate::comparator::{
    FORBIDDEN_AXIOMS, KernelKind, PERMITTED_AXIOMS, VerificationProfile, audit_comparator_config,
};
use crate::error::DrypointError;
use crate::lexer::{AuditPolicy, audit_lean_source};
use crate::sandbox::{
    BwrapCommandSpec, ConfinementMode, find_binary_on_path, verify_strict_confinement_ready,
};

/// Paths to Lean 4 and external verifier kernel binaries.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelBinaryPaths {
    pub lake: Option<PathBuf>,
    pub lean4lean: Option<PathBuf>,
    pub con_leche: Option<PathBuf>,
    pub con_ron: Option<PathBuf>,
    pub nanoda: Option<PathBuf>,
    pub lean4export: Option<PathBuf>,
    pub bwrap: Option<PathBuf>,
}

impl KernelBinaryPaths {
    /// Discover kernel tools from explicit overrides, `PATH`, and `$HOME/.elan/bin`.
    pub fn discover() -> Self {
        let lake = find_binary_on_path("lake").or_else(|| {
            std::env::var_os("HOME")
                .map(PathBuf::from)
                .map(|h| h.join(".elan/bin/lake"))
                .filter(|p| p.is_file())
        });
        Self {
            lake,
            lean4lean: find_binary_on_path("lean4lean"),
            con_leche: find_binary_on_path("con-leche"),
            con_ron: find_binary_on_path("con-ron"),
            nanoda: find_binary_on_path("nanoda_bin").or_else(|| find_binary_on_path("nanoda")),
            lean4export: find_binary_on_path("lean4export"),
            bwrap: find_binary_on_path("bwrap"),
        }
    }
}

/// Verdict emitted by a single Lean 4 verification kernel.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelVerdict {
    pub kernel: KernelKind,
    pub passed: bool,
    pub elapsed_ms: u64,
    pub axioms_observed: BTreeMap<String, Vec<String>>,
    pub detail: String,
}

/// Input parameters for running `--paranoid` multi-kernel verification.
#[derive(Debug, Clone)]
pub struct ParanoidRunConfig {
    pub project_dir: PathBuf,
    pub comparator_path: PathBuf,
    pub solution_path: PathBuf,
    pub challenge_path: Option<PathBuf>,
    pub challenge_module: String,
    pub solution_module: String,
    pub theorems: Vec<String>,
    pub canary_theorem: Option<String>,
    pub compare_challenge_holes: bool,
    pub enforce_landlock_pre_exec: bool,
    pub profile: VerificationProfile,
    pub confinement: ConfinementMode,
    pub audit_policy: AuditPolicy,
    pub binaries: KernelBinaryPaths,
}

/// Full report emitted by `run_paranoid_verification`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParanoidReport {
    pub lean_version: String,
    pub profile: VerificationProfile,
    pub confinement: ConfinementMode,
    pub comparator_blake3: String,
    pub solution_blake3: String,
    pub challenge_blake3: Option<String>,
    pub static_violations: Vec<String>,
    pub comparator_violations: Vec<String>,
    pub canary_verified: bool,
    pub theorems_checked: Vec<String>,
    pub theorem_statements_blake3: String,
    pub axioms_union: Vec<String>,
    pub verdicts: Vec<KernelVerdict>,
    pub passed: bool,
}

fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth: usize = 0;
    let mut in_string = false;
    while i < bytes.len() {
        let ch = src[i..].chars().next().unwrap();
        if block_depth > 0 {
            if src[i..].starts_with("/-") {
                block_depth += 1;
                i += 2;
            } else if src[i..].starts_with("-/") {
                block_depth -= 1;
                i += 2;
                if block_depth == 0 {
                    out.push(' ');
                }
            } else {
                if ch == '\n' {
                    out.push('\n');
                }
                i += ch.len_utf8();
            }
            continue;
        }
        if in_string {
            out.push(ch);
            if ch == '\\' && i + 1 < bytes.len() {
                let next = src[i + 1..].chars().next().unwrap();
                out.push(next);
                i += 1 + next.len_utf8();
            } else {
                if ch == '"' {
                    in_string = false;
                }
                i += ch.len_utf8();
            }
            continue;
        }
        if src[i..].starts_with("--") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if src[i..].starts_with("/-") {
            block_depth = 1;
            i += 2;
            continue;
        }
        if ch == '"' {
            in_string = true;
        }
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn is_lean_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || matches!(ch, '_' | '.' | '\'')
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn extract_theorem_declarations(solution_src: &str) -> BTreeMap<String, String> {
    let cleaned = strip_lean_comments(solution_src);
    let mut decls: BTreeMap<String, String> = BTreeMap::new();
    let mut ns_stack: Vec<String> = Vec::new();
    let bytes = cleaned.as_bytes();
    let mut i = 0;

    while i < cleaned.len() {
        let line_start = i == 0 || bytes[i - 1] == b'\n';
        let ch = cleaned[i..].chars().next().unwrap();
        if line_start {
            let line_end = cleaned[i..]
                .find('\n')
                .map(|off| i + off)
                .unwrap_or(cleaned.len());
            let trimmed = cleaned[i..line_end].trim();
            if let Some(ns_rest) = trimmed.strip_prefix("namespace ") {
                let ns_name: String = ns_rest
                    .trim()
                    .chars()
                    .take_while(|c| is_lean_ident_char(*c))
                    .collect();
                if !ns_name.is_empty() {
                    ns_stack.push(ns_name);
                    i = (line_end + 1).min(cleaned.len());
                    continue;
                }
            } else if trimmed == "end" || trimmed.starts_with("end ") {
                let end_arg = trimmed.strip_prefix("end").unwrap().trim();
                let end_name: String = end_arg
                    .chars()
                    .take_while(|c| is_lean_ident_char(*c))
                    .collect();
                if end_name.is_empty() {
                    ns_stack.pop();
                } else if let Some(pos) = ns_stack.iter().rposition(|n| n == &end_name) {
                    ns_stack.truncate(pos);
                }
                i = (line_end + 1).min(cleaned.len());
                continue;
            }
        }

        let prev_ok = i == 0 || !is_lean_ident_char(cleaned[..i].chars().next_back().unwrap());
        let kw = if prev_ok && cleaned[i..].starts_with("theorem") {
            Some("theorem")
        } else if prev_ok && cleaned[i..].starts_with("lemma") {
            Some("lemma")
        } else {
            None
        };

        if let Some(keyword) = kw {
            let after_kw = i + keyword.len();
            if let Some(next_ch) = cleaned[after_kw..].chars().next()
                && next_ch.is_whitespace()
            {
                let mut pos = after_kw;
                while pos < cleaned.len() && cleaned[pos..].chars().next().unwrap().is_whitespace()
                {
                    pos += cleaned[pos..].chars().next().unwrap().len_utf8();
                }
                let name_start = pos;
                while pos < cleaned.len()
                    && is_lean_ident_char(cleaned[pos..].chars().next().unwrap())
                {
                    pos += cleaned[pos..].chars().next().unwrap().len_utf8();
                }
                let raw_name = &cleaned[name_start..pos];
                if !raw_name.is_empty() {
                    // Scan statement up to top-level `:=` or word `where` outside delimiters/strings.
                    let mut depth: i32 = 0;
                    let mut in_str = false;
                    let mut stmt_end = cleaned.len();
                    let mut scan = pos;
                    while scan < cleaned.len() {
                        let sc = cleaned[scan..].chars().next().unwrap();
                        if in_str {
                            if sc == '\\' && scan + 1 < cleaned.len() {
                                let nx = cleaned[scan + 1..].chars().next().unwrap();
                                scan += 1 + nx.len_utf8();
                                continue;
                            }
                            if sc == '"' {
                                in_str = false;
                            }
                            scan += sc.len_utf8();
                            continue;
                        }
                        if sc == '"' {
                            in_str = true;
                            scan += 1;
                            continue;
                        }
                        match sc {
                            '(' | '[' | '{' => depth += 1,
                            ')' | ']' | '}' => depth = (depth - 1).max(0),
                            _ if depth == 0 && cleaned[scan..].starts_with(":=") => {
                                stmt_end = scan;
                                break;
                            }
                            _ if depth == 0 && cleaned[scan..].starts_with("where") => {
                                let before_ok = scan == 0
                                    || !is_lean_ident_char(
                                        cleaned[..scan].chars().next_back().unwrap(),
                                    );
                                let after_w = scan + 5;
                                let after_ok = after_w >= cleaned.len()
                                    || !is_lean_ident_char(
                                        cleaned[after_w..].chars().next().unwrap(),
                                    );
                                if before_ok && after_ok {
                                    stmt_end = scan;
                                    break;
                                }
                            }
                            _ => {}
                        }
                        scan += sc.len_utf8();
                    }
                    let stmt = normalize_ws(&cleaned[i..stmt_end]);
                    decls
                        .entry(raw_name.to_string())
                        .or_insert_with(|| stmt.clone());
                    if !ns_stack.is_empty() {
                        let full = format!("{}.{raw_name}", ns_stack.join("."));
                        decls.entry(full).or_insert(stmt);
                    }
                    i = stmt_end.min(cleaned.len());
                    continue;
                }
            }
        }

        i += ch.len_utf8();
    }

    decls
}

/// Compute a canonical BLAKE3 digest binding each checked theorem name to its normalized
/// declaration statement extracted from `Solution.lean` (comment- and whitespace-normalized).
pub fn extract_theorem_statements_blake3(solution_src: &str, theorems: &[String]) -> String {
    let decls = extract_theorem_declarations(solution_src);
    let mut binding: BTreeMap<String, Option<String>> = BTreeMap::new();
    for thm in theorems {
        let stmt = decls.get(thm).cloned();
        binding.insert(thm.clone(), stmt);
    }
    let canonical =
        serde_json::to_string(&binding).expect("BTreeMap<String, Option<String>> serializes");
    blake3_hex(canonical.as_bytes())
}

/// Parse `#print axioms <thm>` output from `lean`, including wrapped multi-line `[...]` lists,
/// enforcing every expected theorem is present and depends exclusively on `PERMITTED_AXIOMS`
/// with zero `FORBIDDEN_AXIOMS`.
pub fn parse_print_axioms_output(
    stdout: &str,
    expected_theorems: &[String],
) -> Result<BTreeMap<String, Vec<String>>, DrypointError> {
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let permitted: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();
    let forbidden: BTreeSet<&str> = FORBIDDEN_AXIOMS.iter().copied().collect();

    let mut lines = stdout.lines().peekable();
    while let Some(raw_line) = lines.next() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix('\'')
            && let Some((thm, tail)) = rest.split_once('\'')
        {
            let tail_trimmed = tail.trim();
            if tail_trimmed == "does not depend on any axioms" {
                found.insert(thm.to_string(), Vec::new());
            } else if let Some(list_part) = tail_trimmed.strip_prefix("depends on axioms:") {
                let mut combined = list_part.trim().to_string();
                while !combined.contains(']') {
                    let Some(next_line) = lines.next() else {
                        return Err(DrypointError::KernelVerificationFailed {
                            kernel: "lean4_official".to_string(),
                            detail: format!("unterminated axiom list for theorem '{thm}'"),
                        });
                    };
                    combined.push(' ');
                    combined.push_str(next_line.trim());
                }
                let inner = combined
                    .trim()
                    .trim_start_matches('[')
                    .trim_end_matches(']');
                let axioms: Vec<String> = inner
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(ToString::to_string)
                    .collect();
                for ax in &axioms {
                    if forbidden.contains(ax.as_str()) || !permitted.contains(ax.as_str()) {
                        return Err(DrypointError::KernelVerificationFailed {
                            kernel: "lean4_official".to_string(),
                            detail: format!("theorem '{thm}' uses disallowed axiom '{ax}'"),
                        });
                    }
                }
                found.insert(thm.to_string(), axioms);
            }
        }
    }

    let missing: Vec<&str> = expected_theorems
        .iter()
        .map(String::as_str)
        .filter(|thm| !found.contains_key(*thm))
        .collect();
    if !missing.is_empty() {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lean4_official".to_string(),
            detail: format!("missing #print axioms output for theorem(s): {missing:?}"),
        });
    }

    Ok(found)
}

fn attach_landlock_pre_exec(
    cmd: &mut Command,
    ro_paths: Vec<PathBuf>,
    rw_paths: Vec<PathBuf>,
) -> Result<(), DrypointError> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::process::CommandExt;
        // Safety: apply_landlock_ruleset only invokes Linux syscalls (landlock_create_ruleset,
        // landlock_add_rule, prctl, landlock_restrict_self) on pre-allocated PathBuf slices.
        unsafe {
            cmd.pre_exec(move || {
                crate::sandbox::apply_landlock_ruleset(&ro_paths, &rw_paths)
                    .map(|_| ())
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::PermissionDenied, e))
            });
        }
        Ok(())
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (cmd, ro_paths, rw_paths);
        Err(DrypointError::UnsupportedPlatform)
    }
}

fn build_subcommand(
    cfg: &ParanoidRunConfig,
    program: &Path,
    args: &[String],
    extra_ro: &[PathBuf],
    extra_rw: &[PathBuf],
    extra_env: &[(&str, String)],
) -> Result<Command, DrypointError> {
    match cfg.confinement {
        ConfinementMode::DevUnconfined => {
            let mut cmd = Command::new(program);
            cmd.args(args).current_dir(&cfg.project_dir);
            if let Some(lake_path) = &cfg.binaries.lake
                && let Some(parent) = lake_path.parent()
            {
                let cur_path = std::env::var_os("PATH").unwrap_or_default();
                let mut paths = vec![parent.to_path_buf()];
                paths.extend(std::env::split_paths(&cur_path));
                if let Ok(joined) = std::env::join_paths(paths) {
                    cmd.env("PATH", joined);
                }
            }
            for (k, v) in extra_env {
                cmd.env(k, v);
            }
            if cfg.enforce_landlock_pre_exec {
                let mut ro = vec![
                    PathBuf::from("/usr"),
                    PathBuf::from("/bin"),
                    PathBuf::from("/lib"),
                    PathBuf::from("/lib64"),
                    PathBuf::from("/etc"),
                    PathBuf::from("/proc"),
                    PathBuf::from("/dev"),
                    cfg.project_dir.clone(),
                ];
                if let Some(prog_dir) = program.parent()
                    && !prog_dir.as_os_str().is_empty()
                {
                    ro.push(prog_dir.to_path_buf());
                }
                ro.extend(extra_ro.iter().cloned());
                for maybe_bin in [
                    cfg.binaries.lake.as_deref(),
                    cfg.binaries.lean4lean.as_deref(),
                    cfg.binaries.con_leche.as_deref(),
                    cfg.binaries.con_ron.as_deref(),
                    cfg.binaries.nanoda.as_deref(),
                    cfg.binaries.lean4export.as_deref(),
                ]
                .into_iter()
                .flatten()
                {
                    if let Some(parent) = maybe_bin.parent()
                        && !parent.as_os_str().is_empty()
                    {
                        ro.push(parent.to_path_buf());
                    }
                }
                if let Some(lake_path) = &cfg.binaries.lake
                    && let Some(elan_bin) = lake_path.parent()
                    && let Some(elan_root) = elan_bin.parent()
                {
                    ro.push(elan_root.to_path_buf());
                }
                if let Some(first_rw) = extra_rw.first() {
                    cmd.env("TMPDIR", first_rw);
                }
                let mut rw = extra_rw.to_vec();
                rw.push(PathBuf::from("/dev/null"));
                attach_landlock_pre_exec(&mut cmd, ro, rw)?;
            }
            Ok(cmd)
        }
        ConfinementMode::StrictLinux => {
            verify_strict_confinement_ready()?;
            let bwrap = cfg
                .binaries
                .bwrap
                .clone()
                .or_else(|| find_binary_on_path("bwrap"))
                .ok_or_else(|| {
                    DrypointError::NotFound("bwrap executable not found on PATH".to_string())
                })?;

            let mut ro_binds = vec![
                (PathBuf::from("/usr"), PathBuf::from("/usr")),
                (cfg.project_dir.clone(), cfg.project_dir.clone()),
            ];
            for sys_dir in ["/bin", "/lib", "/lib64"] {
                let p = PathBuf::from(sys_dir);
                if p.exists() {
                    ro_binds.push((p.clone(), p));
                }
            }
            for p in extra_ro {
                if p.exists() {
                    ro_binds.push((p.clone(), p.clone()));
                }
            }
            if let Some(lake_path) = &cfg.binaries.lake
                && let Some(elan_bin) = lake_path.parent()
            {
                ro_binds.push((elan_bin.to_path_buf(), elan_bin.to_path_buf()));
                if let Some(elan_root) = elan_bin.parent() {
                    ro_binds.push((elan_root.to_path_buf(), elan_root.to_path_buf()));
                }
            }

            let rw_binds: Vec<(PathBuf, PathBuf)> =
                extra_rw.iter().map(|p| (p.clone(), p.clone())).collect();
            let mut env_vars = Vec::new();
            if let Some(lake_path) = &cfg.binaries.lake
                && let Some(parent) = lake_path.parent()
            {
                env_vars.push((
                    "PATH".to_string(),
                    format!("{}:/usr/bin:/bin", parent.display()),
                ));
            }
            for (k, v) in extra_env {
                env_vars.push(((*k).to_string(), v.clone()));
            }
            let mut full_cmd = vec![program.display().to_string()];
            full_cmd.extend(args.iter().cloned());

            let spec = BwrapCommandSpec {
                ro_binds,
                rw_binds,
                env_vars,
                chdir: cfg.project_dir.clone(),
                command: full_cmd,
            };
            let mut cmd = Command::new(bwrap);
            cmd.args(spec.build_args());
            Ok(cmd)
        }
    }
}

/// Build strict `nanoda_lib` JSON configuration enforcing the 3 standard axioms.
/// Setting `unpermitted_axiom_hard_error = false` instructs `nanoda_bin` to ignore unreferenced
/// prelude declarations (such as `sorryAx` if present in `Init`) while still failing closed if any
/// checked declaration actually depends on an unpermitted axiom.
pub fn render_nanoda_config_json(export_file: &Path) -> serde_json::Value {
    json!({
        "export_file_path": export_file.display().to_string(),
        "use_stdin": false,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "unpermitted_axiom_hard_error": false,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true
    })
}

/// Snapshot of `lake env printenv` variables so external binaries receive exact `LEAN_PATH`
/// and `LEAN_SYSROOT` without `lake env` overwriting our custom `.olean` directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LakeEnvSnapshot {
    pub lean_path: String,
    pub lean_sysroot: String,
    pub env_path: String,
}

/// Query `lake env printenv` inside `project_dir` (unconfined read-only env inspection).
pub fn query_lake_env(
    cfg: &ParanoidRunConfig,
    lake_bin: &Path,
) -> Result<LakeEnvSnapshot, DrypointError> {
    let mut cmd = Command::new(lake_bin);
    cmd.args(["env", "printenv"]).current_dir(&cfg.project_dir);
    if let Some(parent) = lake_bin.parent() {
        let cur_path = std::env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![parent.to_path_buf()];
        paths.extend(std::env::split_paths(&cur_path));
        if let Ok(joined) = std::env::join_paths(paths) {
            cmd.env("PATH", joined);
        }
    }
    let out = cmd.output()?;
    if !out.status.success() {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lake".to_string(),
            detail: String::from_utf8_lossy(&out.stderr).trim().to_string(),
        });
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut lean_path = String::new();
    let mut lean_sysroot = String::new();
    let mut env_path = String::new();
    for line in stdout.lines() {
        if let Some(v) = line.strip_prefix("LEAN_PATH=") {
            lean_path = v.trim().to_string();
        } else if let Some(v) = line.strip_prefix("LEAN_SYSROOT=") {
            lean_sysroot = v.trim().to_string();
        } else if let Some(v) = line.strip_prefix("PATH=") {
            env_path = v.trim().to_string();
        }
    }
    if lean_path.is_empty() {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lake".to_string(),
            detail: "lake env printenv did not emit LEAN_PATH".to_string(),
        });
    }
    Ok(LakeEnvSnapshot {
        lean_path,
        lean_sysroot,
        env_path,
    })
}

/// Query `lake env printenv LEAN_PATH` inside `project_dir`.
pub fn query_lake_lean_path(
    cfg: &ParanoidRunConfig,
    lake_bin: &Path,
) -> Result<String, DrypointError> {
    Ok(query_lake_env(cfg, lake_bin)?.lean_path)
}

fn module_rel_olean_path(module_name: &str) -> PathBuf {
    let mut rel = PathBuf::new();
    for seg in module_name.split('.') {
        rel.push(seg);
    }
    rel.set_extension("olean");
    rel
}

/// Compile `solution_src` into `<olean_root>/<SolutionMod>.olean` using `lake env lean -o`.
pub fn compile_solution_olean(
    cfg: &ParanoidRunConfig,
    lake_bin: &Path,
    solution_src: &str,
    olean_root: &Path,
) -> Result<PathBuf, DrypointError> {
    let src_dir = tempfile::tempdir_in(&cfg.project_dir)?;
    let lean_file = src_dir.path().join("DrypointSolutionBuild.lean");
    fs::write(&lean_file, solution_src.as_bytes())?;

    let olean_out = olean_root.join(module_rel_olean_path(&cfg.solution_module));
    if let Some(parent) = olean_out.parent() {
        fs::create_dir_all(parent)?;
    }

    let args = vec![
        "env".to_string(),
        "lean".to_string(),
        "-o".to_string(),
        olean_out.display().to_string(),
        lean_file.display().to_string(),
    ];
    let mut cmd = build_subcommand(
        cfg,
        lake_bin,
        &args,
        &[],
        &[src_dir.path().to_path_buf(), olean_root.to_path_buf()],
        &[],
    )?;
    let out = cmd.output()?;
    if !out.status.success() {
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lean4_official".to_string(),
            detail: format!("failed to compile solution .olean: {}", combined.trim()),
        });
    }
    Ok(olean_out)
}

fn run_lean4_official(
    cfg: &ParanoidRunConfig,
    solution_src: &str,
    expected_theorems: &[String],
) -> Result<KernelVerdict, DrypointError> {
    let started = Instant::now();
    let lake_bin = cfg.binaries.lake.as_deref().ok_or_else(|| {
        DrypointError::NotFound("lake binary not found on PATH or ~/.elan/bin/lake".to_string())
    })?;

    let mut check_src = solution_src.to_string();
    if !check_src.ends_with('\n') {
        check_src.push('\n');
    }
    for thm in expected_theorems {
        check_src.push_str(&format!("#print axioms {thm}\n"));
    }

    let tmp_dir = tempfile::tempdir_in(&cfg.project_dir)?;
    let tmp_file = tmp_dir.path().join("DrypointParanoidCheck.lean");
    fs::write(&tmp_file, check_src.as_bytes())?;

    let args = vec![
        "env".to_string(),
        "lean".to_string(),
        tmp_file.display().to_string(),
    ];
    let mut cmd = build_subcommand(
        cfg,
        lake_bin,
        &args,
        &[],
        &[tmp_dir.path().to_path_buf()],
        &[],
    )?;
    let out = cmd.output()?;
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    let combined = format!("{stdout}\n{stderr}");

    if !out.status.success() {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lean4_official".to_string(),
            detail: combined.trim().to_string(),
        });
    }
    if combined.contains("declaration uses 'sorry'") || combined.contains("sorryAx") {
        return Err(DrypointError::KernelVerificationFailed {
            kernel: "lean4_official".to_string(),
            detail: "official Lean kernel reported sorry placeholder".to_string(),
        });
    }

    let axioms_observed = parse_print_axioms_output(&stdout, expected_theorems)?;
    Ok(KernelVerdict {
        kernel: KernelKind::Lean4Official,
        passed: true,
        elapsed_ms: started.elapsed().as_millis() as u64,
        axioms_observed,
        detail: format!("verified {} theorem(s) cleanly", expected_theorems.len()),
    })
}

fn join_lean_path(head: &Path, tail: &str) -> String {
    if tail.is_empty() {
        head.display().to_string()
    } else {
        format!("{}:{tail}", head.display())
    }
}

fn external_kernel_env(
    full_lean_path: String,
    lake_env: &LakeEnvSnapshot,
) -> Vec<(&'static str, String)> {
    let mut envs = vec![("LEAN_PATH", full_lean_path)];
    if !lake_env.lean_sysroot.is_empty() {
        envs.push(("LEAN_SYSROOT", lake_env.lean_sysroot.clone()));
        let ld_path = format!(
            "{}/lib/lean:{}/lib",
            lake_env.lean_sysroot, lake_env.lean_sysroot
        );
        envs.push(("LD_LIBRARY_PATH", ld_path));
    }
    if !lake_env.env_path.is_empty() {
        envs.push(("PATH", lake_env.env_path.clone()));
    }
    envs
}

fn run_external_olean_kernel(
    cfg: &ParanoidRunConfig,
    kernel: KernelKind,
    bin_path: Option<&Path>,
    olean_root: &Path,
    lake_env: &LakeEnvSnapshot,
    expected_theorems: &[String],
) -> Result<KernelVerdict, DrypointError> {
    let started = Instant::now();
    let bin = bin_path.ok_or_else(|| {
        DrypointError::NotFound(format!(
            "kernel binary for '{}' not found on PATH",
            kernel.as_str()
        ))
    })?;
    let base_lean_path = lake_env.lean_path.as_str();
    let full_lean_path = join_lean_path(olean_root, base_lean_path);

    let (target_bin, args, rw_dirs) = match kernel {
        KernelKind::Lean4Lean => (
            bin,
            vec!["--fresh".to_string(), cfg.solution_module.clone()],
            vec![],
        ),
        KernelKind::ConLeche | KernelKind::ConRon => {
            let mut cmd_args = vec!["--olean".to_string()];
            if cfg.compare_challenge_holes {
                cmd_args.push(format!("--trusted-search-path={base_lean_path}"));
                cmd_args.push(format!("--search-path={full_lean_path}"));
                cmd_args.push("--compare".to_string());
                cmd_args.push("--".to_string());
                cmd_args.push(cfg.challenge_module.clone());
                cmd_args.push(cfg.solution_module.clone());
            } else {
                cmd_args.push(format!("--search-path={full_lean_path}"));
                cmd_args.push("--".to_string());
                cmd_args.push(cfg.solution_module.clone());
            }
            (bin, cmd_args, vec![])
        }
        KernelKind::Nanoda => {
            let export_bin = cfg.binaries.lean4export.as_deref().ok_or_else(|| {
                DrypointError::NotFound("lean4export binary required for nanoda kernel".to_string())
            })?;
            let tmp_dir = tempfile::tempdir_in(&cfg.project_dir)?;
            let export_path = tmp_dir.path().join("solution.export");
            let cfg_path = tmp_dir.path().join("nanoda_config.json");

            let mut exp_args = vec![cfg.solution_module.clone(), "--".to_string()];
            exp_args.extend(expected_theorems.iter().cloned());

            let exp_envs = external_kernel_env(full_lean_path.clone(), lake_env);
            let mut exp_cmd = build_subcommand(
                cfg,
                export_bin,
                &exp_args,
                &[olean_root.to_path_buf()],
                &[tmp_dir.path().to_path_buf()],
                &exp_envs,
            )?;
            let exp_out = exp_cmd.output()?;
            if !exp_out.status.success() {
                return Err(DrypointError::KernelVerificationFailed {
                    kernel: "nanoda".to_string(),
                    detail: format!(
                        "lean4export failed: {}",
                        String::from_utf8_lossy(&exp_out.stderr).trim()
                    ),
                });
            }
            fs::write(&export_path, &exp_out.stdout)?;
            let nanoda_cfg = render_nanoda_config_json(&export_path);
            fs::write(&cfg_path, serde_json::to_vec_pretty(&nanoda_cfg)?)?;

            let mut nanoda_cmd = build_subcommand(
                cfg,
                bin,
                &[cfg_path.display().to_string()],
                &[],
                &[tmp_dir.path().to_path_buf()],
                &[],
            )?;
            let nanoda_out = nanoda_cmd.output()?;
            if !nanoda_out.status.success() {
                let combined = format!(
                    "{}\n{}",
                    String::from_utf8_lossy(&nanoda_out.stdout),
                    String::from_utf8_lossy(&nanoda_out.stderr)
                );
                return Err(DrypointError::KernelVerificationFailed {
                    kernel: "nanoda".to_string(),
                    detail: combined.trim().to_string(),
                });
            }
            return Ok(KernelVerdict {
                kernel: KernelKind::Nanoda,
                passed: true,
                elapsed_ms: started.elapsed().as_millis() as u64,
                axioms_observed: BTreeMap::new(),
                detail: format!(
                    "nanoda checked {} theorem cone(s) under 3-axiom allowlist",
                    expected_theorems.len()
                ),
            });
        }
        KernelKind::Lean4Official => unreachable!("handled by run_lean4_official"),
    };

    let envs = external_kernel_env(full_lean_path, lake_env);
    let mut cmd = build_subcommand(
        cfg,
        target_bin,
        &args,
        &[olean_root.to_path_buf()],
        &rw_dirs,
        &envs,
    )?;
    let out = cmd.output()?;
    if !out.status.success() {
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return Err(DrypointError::KernelVerificationFailed {
            kernel: kernel.as_str().to_string(),
            detail: combined.trim().to_string(),
        });
    }

    Ok(KernelVerdict {
        kernel,
        passed: true,
        elapsed_ms: started.elapsed().as_millis() as u64,
        axioms_observed: BTreeMap::new(),
        detail: format!("{} replay passed", kernel.as_str()),
    })
}

fn run_single_kernel(
    cfg: &ParanoidRunConfig,
    kernel: KernelKind,
    solution_src: &str,
    olean_dir: Option<&(tempfile::TempDir, LakeEnvSnapshot)>,
    expected_theorems: &[String],
) -> Result<KernelVerdict, DrypointError> {
    match kernel {
        KernelKind::Lean4Official => run_lean4_official(cfg, solution_src, expected_theorems),
        KernelKind::Lean4Lean => {
            let (dir, lake_env) = olean_dir.expect("compiled olean");
            run_external_olean_kernel(
                cfg,
                kernel,
                cfg.binaries.lean4lean.as_deref(),
                dir.path(),
                lake_env,
                expected_theorems,
            )
        }
        KernelKind::ConLeche => {
            let (dir, lake_env) = olean_dir.expect("compiled olean");
            run_external_olean_kernel(
                cfg,
                kernel,
                cfg.binaries.con_leche.as_deref(),
                dir.path(),
                lake_env,
                expected_theorems,
            )
        }
        KernelKind::ConRon => {
            let (dir, lake_env) = olean_dir.expect("compiled olean");
            run_external_olean_kernel(
                cfg,
                kernel,
                cfg.binaries.con_ron.as_deref(),
                dir.path(),
                lake_env,
                expected_theorems,
            )
        }
        KernelKind::Nanoda => {
            let (dir, lake_env) = olean_dir.expect("compiled olean");
            run_external_olean_kernel(
                cfg,
                kernel,
                cfg.binaries.nanoda.as_deref(),
                dir.path(),
                lake_env,
                expected_theorems,
            )
        }
    }
}

fn run_kernels_in_order(
    cfg: &ParanoidRunConfig,
    solution_src: &str,
    olean_dir: Option<&(tempfile::TempDir, LakeEnvSnapshot)>,
    required: &[KernelKind],
    expected_theorems: &[String],
) -> Result<Vec<KernelVerdict>, DrypointError> {
    if required.len() <= 1 {
        let mut out = Vec::with_capacity(required.len());
        for &kernel in required {
            out.push(run_single_kernel(
                cfg,
                kernel,
                solution_src,
                olean_dir,
                expected_theorems,
            )?);
        }
        return Ok(out);
    }

    let outcomes: Vec<(
        KernelKind,
        std::thread::Result<Result<KernelVerdict, DrypointError>>,
    )> = std::thread::scope(|scope| {
        let handles: Vec<_> = required
            .iter()
            .map(|&kernel| {
                (
                    kernel,
                    scope.spawn(move || {
                        run_single_kernel(cfg, kernel, solution_src, olean_dir, expected_theorems)
                    }),
                )
            })
            .collect();
        handles
            .into_iter()
            .map(|(kernel, handle)| (kernel, handle.join()))
            .collect()
    });

    let mut verdicts = Vec::with_capacity(outcomes.len());
    for (kernel, joined) in outcomes {
        match joined {
            Ok(res) => verdicts.push(res?),
            Err(_) => {
                return Err(DrypointError::KernelVerificationFailed {
                    kernel: kernel.as_str().to_string(),
                    detail: "kernel verifier worker thread panicked".to_string(),
                });
            }
        }
    }
    Ok(verdicts)
}

/// Execute static gating, comparator auditing, anti-vacuity canary checks, and confined multi-kernel replay.
pub fn run_paranoid_verification(cfg: &ParanoidRunConfig) -> Result<ParanoidReport, DrypointError> {
    if !cfg.project_dir.is_dir() {
        return Err(DrypointError::NotFound(format!(
            "Lean project directory not found: {}",
            cfg.project_dir.display()
        )));
    }
    if !cfg.solution_path.is_file() {
        return Err(DrypointError::NotFound(format!(
            "Solution Lean file not found: {}",
            cfg.solution_path.display()
        )));
    }

    let comp_audit = audit_comparator_config(&cfg.comparator_path, cfg.profile)?;
    if !comp_audit.passed {
        return Err(DrypointError::ComparatorAudit(
            comp_audit.violations.join(", "),
        ));
    }
    let comparator_blake3 = blake3_hex(&fs::read(&cfg.comparator_path)?);

    let solution_src = fs::read_to_string(&cfg.solution_path)?;
    let static_audit = audit_lean_source(&solution_src, &cfg.audit_policy);
    if !static_audit.passed {
        return Err(DrypointError::StaticGate(
            static_audit.violations.join(", "),
        ));
    }
    let solution_blake3 = blake3_hex(solution_src.as_bytes());

    let challenge_blake3 = match &cfg.challenge_path {
        Some(p) => {
            if !p.is_file() {
                return Err(DrypointError::NotFound(format!(
                    "Challenge Lean file not found: {}",
                    p.display()
                )));
            }
            let ch_src = fs::read_to_string(p)?;
            let ch_audit = audit_lean_source(&ch_src, &cfg.audit_policy);
            if !ch_audit.passed {
                return Err(DrypointError::StaticGate(format!(
                    "Challenge failed static gate: {}",
                    ch_audit.violations.join(", ")
                )));
            }
            Some(blake3_hex(ch_src.as_bytes()))
        }
        None => None,
    };

    let mut expected_theorems = cfg.theorems.clone();
    if let Some(canary) = &cfg.canary_theorem
        && !expected_theorems.iter().any(|t| t == canary)
    {
        expected_theorems.push(canary.clone());
    }
    if expected_theorems.is_empty() {
        return Err(DrypointError::InvalidInput(
            "at least one expected theorem or canary theorem must be specified".to_string(),
        ));
    }

    let required = cfg.profile.required_kernels();
    let needs_external_olean = required.iter().any(|k| *k != KernelKind::Lean4Official);

    let mut axioms_set = BTreeSet::new();

    // Always compile .olean only when external kernels need it.
    let olean_dir = if needs_external_olean {
        let lake_bin = cfg.binaries.lake.as_deref().ok_or_else(|| {
            DrypointError::NotFound("lake binary not found on PATH or ~/.elan/bin/lake".to_string())
        })?;
        let dir = tempfile::tempdir_in(&cfg.project_dir)?;
        compile_solution_olean(cfg, lake_bin, &solution_src, dir.path())?;
        let lake_env = query_lake_env(cfg, lake_bin)?;
        // If solution_module shares a top-level namespace (e.g. `Drypoint.Solution`), mirror sibling
        // .olean files from matching search-path entries so Lean.findOLean does not shadow them.
        if let Some((top_ns, _)) = cfg.solution_module.split_once('.') {
            let ns_dir = dir.path().join(top_ns);
            if ns_dir.is_dir() {
                for lp_entry in std::env::split_paths(&lake_env.lean_path) {
                    let existing_ns = lp_entry.join(top_ns);
                    if existing_ns.is_dir()
                        && let Ok(entries) = fs::read_dir(&existing_ns)
                    {
                        for entry in entries.flatten() {
                            let src = entry.path();
                            let dst = ns_dir.join(entry.file_name());
                            if !dst.exists() && src.is_file() {
                                let _ = fs::copy(&src, &dst);
                            }
                        }
                    }
                }
            }
        }
        Some((dir, lake_env))
    } else {
        None
    };

    let verdicts = run_kernels_in_order(
        cfg,
        &solution_src,
        olean_dir.as_ref(),
        &required,
        &expected_theorems,
    )?;
    for verdict in &verdicts {
        for axs in verdict.axioms_observed.values() {
            for ax in axs {
                axioms_set.insert(ax.clone());
            }
        }
    }

    let mut theorems_checked: Vec<String> = Vec::new();
    for thm in &cfg.theorems {
        if !theorems_checked.iter().any(|t| t == thm) {
            theorems_checked.push(thm.clone());
        }
    }
    let theorem_statements_blake3 =
        extract_theorem_statements_blake3(&solution_src, &theorems_checked);

    let canary_verified = match &cfg.canary_theorem {
        Some(canary) => verdicts.iter().any(|v| {
            v.kernel == KernelKind::Lean4Official && v.axioms_observed.contains_key(canary)
        }),
        None => false,
    };
    let passed = verdicts.iter().all(|v| v.passed) && canary_verified;

    Ok(ParanoidReport {
        lean_version: "leanprover/lean4:v4.36.0".to_string(),
        profile: cfg.profile,
        confinement: cfg.confinement,
        comparator_blake3,
        solution_blake3,
        challenge_blake3,
        static_violations: static_audit.violations,
        comparator_violations: comp_audit.violations,
        canary_verified,
        theorems_checked,
        theorem_statements_blake3,
        axioms_union: axioms_set.into_iter().collect(),
        verdicts,
        passed,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn parses_print_axioms_and_rejects_disallowed_axioms() {
        let sample = "'Drypoint.Gate.reference_candidate_safe' depends on axioms: [propext, Quot.sound]\n\
                      'Drypoint.PVGStackelberg.src_reward_sign_flip' does not depend on any axioms\n";
        let expected = vec![
            "Drypoint.Gate.reference_candidate_safe".to_string(),
            "Drypoint.PVGStackelberg.src_reward_sign_flip".to_string(),
        ];
        let parsed = parse_print_axioms_output(sample, &expected).unwrap();
        assert_eq!(parsed["Drypoint.Gate.reference_candidate_safe"].len(), 2);
        assert!(parsed["Drypoint.PVGStackelberg.src_reward_sign_flip"].is_empty());

        let evil = "'Drypoint.Solution.bad' depends on axioms: [propext, sorryAx]\n";
        assert!(parse_print_axioms_output(evil, &["Drypoint.Solution.bad".to_string()]).is_err());

        let trust_compiler =
            "'Drypoint.Solution.bad2' depends on axioms: [Lean.ofReduceBool, propext]\n";
        assert!(
            parse_print_axioms_output(trust_compiler, &["Drypoint.Solution.bad2".to_string()])
                .is_err()
        );

        let multiline_clean = "'Drypoint.CoDeLoRA.unprojected_positive_overlap_exceeds_orthogonal' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n";
        let parsed_multi = parse_print_axioms_output(
            multiline_clean,
            &["Drypoint.CoDeLoRA.unprojected_positive_overlap_exceeds_orthogonal".to_string()],
        )
        .unwrap();
        assert_eq!(
            parsed_multi["Drypoint.CoDeLoRA.unprojected_positive_overlap_exceeds_orthogonal"].len(),
            3
        );

        let multiline_evil =
            "'Drypoint.Solution.wrapped' depends on axioms: [propext,\n sorryAx]\n";
        assert!(
            parse_print_axioms_output(multiline_evil, &["Drypoint.Solution.wrapped".to_string()])
                .is_err()
        );

        let missing = "'Other.thm' does not depend on any axioms\n";
        assert!(parse_print_axioms_output(missing, &expected).is_err());
    }

    #[test]
    fn nanoda_config_is_fail_closed() {
        let cfg = render_nanoda_config_json(Path::new("/tmp/out.export"));
        assert_eq!(cfg["unsafe_permit_all_axioms"], false);
        assert_eq!(
            cfg["permitted_axioms"],
            serde_json::json!(["propext", "Quot.sound", "Classical.choice"])
        );
    }

    fn write_exec_script(dir: &Path, name: &str, body: &str) -> PathBuf {
        let p = dir.join(name);
        fs::write(&p, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        p
    }

    #[test]
    fn paranoid_five_kernel_orchestrator_requires_unanimous_pass() {
        let dir = tempfile::tempdir().unwrap();
        let proj = dir.path().join("proj");
        let bin_dir = dir.path().join("bins");
        fs::create_dir_all(&proj).unwrap();
        fs::create_dir_all(&bin_dir).unwrap();

        let comp = proj.join("comparator.json");
        fs::write(
            &comp,
            r#"{
              "lean_version": "leanprover/lean4:v4.36.0",
              "paranoid": true,
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "forbidden_axioms": ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"],
              "kernels": ["lean4_official", "nanoda", "lean4lean", "con-leche", "con-ron"]
            }"#,
        )
        .unwrap();

        let sol = proj.join("Solution.lean");
        fs::write(
            &sol,
            "import Drypoint.Challenge\ntheorem ok : True := True.intro\ntheorem canary : True := True.intro\n",
        )
        .unwrap();

        let lake = write_exec_script(
            &bin_dir,
            "lake",
            r#"
if [ "$1" = "env" ] && [ "$2" = "printenv" ]; then
  echo "LEAN_PATH=/tmp/base_lean"
  echo "LEAN_SYSROOT=/tmp/sysroot"
  echo "PATH=/usr/bin:/bin"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ] && [ "$3" = "-o" ]; then
  mkdir -p "$(dirname "$4")"
  touch "$4"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ]; then
  echo "'ok' depends on axioms: [propext]"
  echo "'canary' does not depend on any axioms"
  exit 0
fi
shift
exec "$@"
"#,
        );
        let lean4lean = write_exec_script(&bin_dir, "lean4lean", "exit 0");
        let con_leche = write_exec_script(&bin_dir, "con-leche", "exit 0");
        let con_ron = write_exec_script(&bin_dir, "con-ron", "exit 0");
        let lean4export = write_exec_script(&bin_dir, "lean4export", "echo '# export'");
        let nanoda = write_exec_script(&bin_dir, "nanoda_bin", "exit 0");

        let cfg = ParanoidRunConfig {
            project_dir: proj.clone(),
            comparator_path: comp.clone(),
            solution_path: sol.clone(),
            challenge_path: None,
            challenge_module: "Drypoint.Challenge".to_string(),
            solution_module: "Drypoint.Solution".to_string(),
            theorems: vec!["ok".to_string()],
            canary_theorem: Some("canary".to_string()),
            compare_challenge_holes: false,
            enforce_landlock_pre_exec: false,
            profile: VerificationProfile::Paranoid,
            confinement: ConfinementMode::DevUnconfined,
            audit_policy: AuditPolicy::default(),
            binaries: KernelBinaryPaths {
                lake: Some(lake),
                lean4lean: Some(lean4lean),
                con_leche: Some(con_leche),
                con_ron: Some(con_ron.clone()),
                nanoda: Some(nanoda),
                lean4export: Some(lean4export),
                bwrap: None,
            },
        };

        let report = run_paranoid_verification(&cfg).unwrap();
        assert!(report.passed);
        assert!(report.canary_verified);
        assert_eq!(report.verdicts.len(), 5);

        // If con-ron rejects, paranoid verification fails closed.
        let failing_con_ron = write_exec_script(&bin_dir, "con-ron", "exit 1");
        let mut bad_cfg = cfg;
        bad_cfg.binaries.con_ron = Some(failing_con_ron);
        let err = run_paranoid_verification(&bad_cfg).unwrap_err();
        assert!(matches!(
            err,
            DrypointError::KernelVerificationFailed { ref kernel, .. } if kernel == "con-ron"
        ));
    }

    #[test]
    fn paranoid_five_kernel_runs_concurrently_and_preserves_order() {
        let dir = tempfile::tempdir().unwrap();
        let proj = dir.path().join("proj");
        let bin_dir = dir.path().join("bins");
        let barrier_dir = dir.path().join("barrier");
        fs::create_dir_all(&proj).unwrap();
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(&barrier_dir).unwrap();

        let comp = proj.join("comparator.json");
        fs::write(
            &comp,
            r#"{
              "lean_version": "leanprover/lean4:v4.36.0",
              "paranoid": true,
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "forbidden_axioms": ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"],
              "kernels": ["lean4_official", "nanoda", "lean4lean", "con-leche", "con-ron"]
            }"#,
        )
        .unwrap();

        let sol = proj.join("Solution.lean");
        fs::write(
            &sol,
            "import Drypoint.Challenge\ntheorem ok : True := True.intro\ntheorem canary : True := True.intro\n",
        )
        .unwrap();

        // Deterministic rendezvous barrier: each kernel touches its marker and waits for all 5.
        // Sequential execution cannot satisfy the barrier and exits non-zero; concurrent passes.
        let bdir = barrier_dir.display();
        let barrier_snippet = |name: &str| {
            format!(
                r#"
touch "{bdir}/{name}"
i=0
while [ $i -lt 100 ]; do
  if [ -f "{bdir}/lean4_official" ] && [ -f "{bdir}/nanoda" ] && [ -f "{bdir}/lean4lean" ] && [ -f "{bdir}/con-leche" ] && [ -f "{bdir}/con-ron" ]; then
    break
  fi
  sleep 0.05
  i=$((i + 1))
done
if [ ! -f "{bdir}/lean4_official" ] || [ ! -f "{bdir}/nanoda" ] || [ ! -f "{bdir}/lean4lean" ] || [ ! -f "{bdir}/con-leche" ] || [ ! -f "{bdir}/con-ron" ]; then
  exit 1
fi
"#
            )
        };

        let lake_body = format!(
            r#"
if [ "$1" = "env" ] && [ "$2" = "printenv" ]; then
  echo "LEAN_PATH=/tmp/base_lean"
  echo "LEAN_SYSROOT=/tmp/sysroot"
  echo "PATH=/usr/bin:/bin"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ] && [ "$3" = "-o" ]; then
  mkdir -p "$(dirname "$4")"
  touch "$4"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ]; then
  {}
  echo "'ok' depends on axioms: [propext]"
  echo "'canary' does not depend on any axioms"
  exit 0
fi
shift
exec "$@"
"#,
            barrier_snippet("lean4_official")
        );
        let lake = write_exec_script(&bin_dir, "lake", &lake_body);
        let lean4lean = write_exec_script(
            &bin_dir,
            "lean4lean",
            &format!("{}\nexit 0", barrier_snippet("lean4lean")),
        );
        let con_leche = write_exec_script(
            &bin_dir,
            "con-leche",
            &format!("{}\nexit 0", barrier_snippet("con-leche")),
        );
        let con_ron = write_exec_script(
            &bin_dir,
            "con-ron",
            &format!("{}\nexit 0", barrier_snippet("con-ron")),
        );
        let lean4export = write_exec_script(&bin_dir, "lean4export", "echo '# export'");
        let nanoda = write_exec_script(
            &bin_dir,
            "nanoda_bin",
            &format!("{}\nexit 0", barrier_snippet("nanoda")),
        );

        let cfg = ParanoidRunConfig {
            project_dir: proj,
            comparator_path: comp,
            solution_path: sol,
            challenge_path: None,
            challenge_module: "Drypoint.Challenge".to_string(),
            solution_module: "Drypoint.Solution".to_string(),
            theorems: vec!["ok".to_string()],
            canary_theorem: Some("canary".to_string()),
            compare_challenge_holes: false,
            enforce_landlock_pre_exec: false,
            profile: VerificationProfile::Paranoid,
            confinement: ConfinementMode::DevUnconfined,
            audit_policy: AuditPolicy::default(),
            binaries: KernelBinaryPaths {
                lake: Some(lake),
                lean4lean: Some(lean4lean),
                con_leche: Some(con_leche),
                con_ron: Some(con_ron),
                nanoda: Some(nanoda),
                lean4export: Some(lean4export),
                bwrap: None,
            },
        };

        let report = run_paranoid_verification(&cfg).unwrap();
        assert!(report.passed);
        assert_eq!(report.verdicts.len(), 5);
        assert_eq!(
            report.verdicts.iter().map(|v| v.kernel).collect::<Vec<_>>(),
            VerificationProfile::Paranoid.required_kernels()
        );
    }

    #[test]
    fn missing_canary_marks_report_unverified_and_failed() {
        let dir = tempfile::tempdir().unwrap();
        let proj = dir.path().join("proj");
        let bin_dir = dir.path().join("bins");
        fs::create_dir_all(&proj).unwrap();
        fs::create_dir_all(&bin_dir).unwrap();

        let comp = proj.join("comparator.json");
        fs::write(
            &comp,
            r#"{
              "lean_version": "leanprover/lean4:v4.36.0",
              "paranoid": true,
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "forbidden_axioms": ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"],
              "kernels": ["lean4_official", "nanoda", "lean4lean", "con-leche", "con-ron"]
            }"#,
        )
        .unwrap();

        let sol = proj.join("Solution.lean");
        fs::write(
            &sol,
            "import Drypoint.Challenge\ntheorem ok : True := True.intro\n",
        )
        .unwrap();

        let lake = write_exec_script(
            &bin_dir,
            "lake",
            r#"
if [ "$1" = "env" ] && [ "$2" = "printenv" ]; then
  echo "LEAN_PATH=/tmp/base_lean"
  echo "LEAN_SYSROOT=/tmp/sysroot"
  echo "PATH=/usr/bin:/bin"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ] && [ "$3" = "-o" ]; then
  mkdir -p "$(dirname "$4")"
  touch "$4"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ]; then
  echo "'ok' does not depend on any axioms"
  exit 0
fi
shift
exec "$@"
"#,
        );
        let cfg = ParanoidRunConfig {
            project_dir: proj,
            comparator_path: comp,
            solution_path: sol,
            challenge_path: None,
            challenge_module: "Drypoint.Challenge".to_string(),
            solution_module: "Drypoint.Solution".to_string(),
            theorems: vec!["ok".to_string()],
            canary_theorem: None,
            compare_challenge_holes: false,
            enforce_landlock_pre_exec: false,
            profile: VerificationProfile::Paranoid,
            confinement: ConfinementMode::DevUnconfined,
            audit_policy: AuditPolicy::default(),
            binaries: KernelBinaryPaths {
                lake: Some(lake),
                lean4lean: Some(write_exec_script(&bin_dir, "lean4lean", "exit 0")),
                con_leche: Some(write_exec_script(&bin_dir, "con-leche", "exit 0")),
                con_ron: Some(write_exec_script(&bin_dir, "con-ron", "exit 0")),
                nanoda: Some(write_exec_script(&bin_dir, "nanoda_bin", "exit 0")),
                lean4export: Some(write_exec_script(
                    &bin_dir,
                    "lean4export",
                    "echo '# export'",
                )),
                bwrap: None,
            },
        };

        let report = run_paranoid_verification(&cfg).unwrap();
        assert!(!report.canary_verified);
        assert!(!report.passed);
        assert_eq!(report.theorems_checked, vec!["ok".to_string()]);
        assert_eq!(report.theorem_statements_blake3.len(), 64);
    }

    #[test]
    fn theorem_statements_digest_binds_statement_and_ignores_comments() {
        let thms = vec!["Drypoint.Solution.ok".to_string()];
        let s1 = "namespace Drypoint.Solution\n-- comment\ntheorem ok : True := True.intro\nend Drypoint.Solution\n";
        let s2 = "namespace Drypoint.Solution\n/- block comment theorem ok : False := by -/\ntheorem ok :   True   :=\n  True.intro\nend Drypoint.Solution\n";
        let s3 =
            "namespace Drypoint.Solution\ntheorem ok : 1 + 1 = 2 := rfl\nend Drypoint.Solution\n";
        assert_eq!(
            extract_theorem_statements_blake3(s1, &thms),
            extract_theorem_statements_blake3(s2, &thms)
        );
        assert_ne!(
            extract_theorem_statements_blake3(s1, &thms),
            extract_theorem_statements_blake3(s3, &thms)
        );
    }
}
