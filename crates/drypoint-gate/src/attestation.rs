use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use serde::{Deserialize, Serialize};

use crate::comparator::{KernelKind, PERMITTED_AXIOMS, VerificationProfile};
use crate::error::DrypointError;
use crate::kernel::ParanoidReport;

/// Schema identifier for open-standard `drypoint` witness attestations.
pub const ATTESTATION_SCHEMA: &str = "drypoint-lean-paranoid-v1";

/// Schema identifier for Durer `v1.0` interoperable external Lean attestations.
pub const DURER_ATTESTATION_SCHEMA: &str = "durer-lean-paranoid-v1";

/// Domain separator prefixed to canonical bytes signed by `LeanParanoid` witnesses.
pub const WITNESS_DOMAIN_SEP: &[u8] = b"DRYPOINT-WITNESS-V1\0";

/// Domain separator prefixed to BLAKE3 hex digests signed for `durer-lean-paranoid-v1`.
pub const DURER_LEAN_PARANOID_DOMAIN_SEP: &[u8] = b"durer-lean-paranoid-v1:";

/// Output wire format for signed Lean `--paranoid` attestations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum AttestationFormat {
    #[default]
    DrypointV1,
    DurerV1,
}

/// Signed external Lean `--paranoid` witness attestation matching Durer `v1.0`
/// `ExternalLeanAttestation` (`durer-lean-paranoid-v1`) bit-for-bit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExternalLeanAttestation {
    pub schema: String,
    pub verifier_id: String,
    pub verifier_pubkey_hex: String,
    pub lean_toolchain: String,
    pub artifact_digest_hex: String,
    pub solution_blake3_hex: String,
    pub kernels_passed: Vec<String>,
    pub axioms_used: Vec<String>,
    pub negative_canary_rejected: bool,
    pub overall_pass: bool,
    pub signature_hex: String,
}

/// Witness role emitted by `drypoint`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum WitnessRole {
    LeanParanoid,
}

/// Signed payload binding Lean verification report digests and multi-kernel verdicts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanParanoidPayload {
    pub schema: String,
    pub witness_id: String,
    pub role: WitnessRole,
    pub lean_version: String,
    pub artifact_digest_hex: String,
    pub comparator_blake3: String,
    pub solution_blake3: String,
    pub challenge_blake3: Option<String>,
    pub canary_verified: bool,
    pub theorems_checked: Vec<String>,
    pub theorem_statements_blake3: String,
    pub axioms_observed: Vec<String>,
    pub kernels_passed: Vec<KernelKind>,
}

/// Complete Ed25519-signed `LeanParanoid` witness attestation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignedWitnessAttestation {
    pub payload: LeanParanoidPayload,
    pub pubkey_hex: String,
    pub signature_hex: String,
}

/// Compute lowercase 64-char hex BLAKE3 digest of `data`.
pub fn blake3_hex(data: &[u8]) -> String {
    hex::encode(blake3::hash(data).as_bytes())
}

/// Canonical per-file BLAKE3 manifest and aggregate directory digest compatible with Durer `v1.0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonicalDirDigest {
    pub canonical_digest_hex: String,
    pub files: BTreeMap<String, String>,
}

const EXCLUDED_MANIFEST_FILES: [&str; 2] = ["attestation.json", "durer.receipt.sig"];

fn collect_payload_files(
    root: &Path,
    dir: &Path,
    out: &mut BTreeMap<String, String>,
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
                "symlink not allowed in canonical payload directory: {}",
                path.display()
            )));
        }
        if meta.is_dir() {
            collect_payload_files(root, &path, out)?;
        } else if meta.is_file() {
            let rel = path
                .strip_prefix(root)
                .map_err(|e| DrypointError::InvalidInput(e.to_string()))?
                .to_string_lossy()
                .replace('\\', "/");
            if EXCLUDED_MANIFEST_FILES.contains(&rel.as_str()) {
                continue;
            }
            out.insert(rel, blake3_hex(&fs::read(&path)?));
        }
    }
    Ok(())
}

/// Recursively hash every regular payload file inside `dir` using BLAKE3 (rejecting symlinks and
/// skipping root `attestation.json` / `durer.receipt.sig` to match Durer `v1.0` canonical manifests).
pub fn hash_payload_directory(dir: &Path) -> Result<BTreeMap<String, String>, DrypointError> {
    let meta = fs::symlink_metadata(dir).map_err(|_| {
        DrypointError::NotFound(format!("payload directory not found: {}", dir.display()))
    })?;
    if meta.file_type().is_symlink() {
        return Err(DrypointError::InvalidInput(format!(
            "symlink not allowed in canonical payload directory: {}",
            dir.display()
        )));
    }
    if !meta.is_dir() {
        return Err(DrypointError::NotFound(format!(
            "payload directory not found: {}",
            dir.display()
        )));
    }
    let mut files = BTreeMap::new();
    collect_payload_files(dir, dir, &mut files)?;
    if files.is_empty() {
        return Err(DrypointError::InvalidInput(format!(
            "payload directory contains no payload files: {}",
            dir.display()
        )));
    }
    Ok(files)
}

/// Compute the deterministic canonical BLAKE3 digest over sorted per-file hashes in `dir`.
pub fn compute_canonical_dir_digest(dir: &Path) -> Result<CanonicalDirDigest, DrypointError> {
    let files = hash_payload_directory(dir)?;
    let canonical_json = serde_json::to_string(&files)?;
    let canonical_digest_hex = blake3_hex(canonical_json.as_bytes());
    Ok(CanonicalDirDigest {
        canonical_digest_hex,
        files,
    })
}

/// Compute the BLAKE3 digest of a regular file or canonical payload directory (rejecting symlinks).
pub fn compute_artifact_digest(path: &Path) -> Result<String, DrypointError> {
    let meta = fs::symlink_metadata(path).map_err(|_| {
        DrypointError::NotFound(format!("artifact path not found: {}", path.display()))
    })?;
    if meta.file_type().is_symlink() {
        return Err(DrypointError::InvalidInput(format!(
            "symlink not allowed for artifact digest: {}",
            path.display()
        )));
    }
    if meta.is_file() {
        Ok(blake3_hex(&fs::read(path)?))
    } else if meta.is_dir() {
        Ok(compute_canonical_dir_digest(path)?.canonical_digest_hex)
    } else {
        Err(DrypointError::NotFound(format!(
            "artifact path is neither a regular file nor directory: {}",
            path.display()
        )))
    }
}

/// Validate that a hex string encodes 32 bytes (e.g. a BLAKE3 digest or Ed25519 public key).
pub fn validate_hex_32(digest_hex: &str) -> Result<[u8; 32], DrypointError> {
    let bytes = hex::decode(digest_hex.trim())
        .map_err(|e| DrypointError::InvalidDigest(format!("invalid hex string: {e}")))?;
    let arr: [u8; 32] = bytes.try_into().map_err(|v: Vec<u8>| {
        DrypointError::InvalidDigest(format!("expected 32 bytes, got {}", v.len()))
    })?;
    Ok(arr)
}

/// Generate a fresh Ed25519 signing key from OS entropy via `getrandom`.
pub fn generate_ed25519_signing_key() -> Result<SigningKey, DrypointError> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed)
        .map_err(|e| DrypointError::InvalidSignature(format!("OS RNG failure: {e}")))?;
    Ok(SigningKey::from_bytes(&seed))
}

/// Enforce that private key files are mode `0600` or stricter on Unix systems.
#[cfg(unix)]
pub fn enforce_keyfile_permissions(path: &Path) -> Result<(), DrypointError> {
    use std::os::unix::fs::PermissionsExt;
    let meta = fs::metadata(path)?;
    let mode = meta.permissions().mode() & 0o777;
    if mode & 0o077 != 0 {
        return Err(DrypointError::InsecureKeyPermissions {
            path: path.display().to_string(),
            mode,
        });
    }
    Ok(())
}

#[cfg(not(unix))]
pub fn enforce_keyfile_permissions(_path: &Path) -> Result<(), DrypointError> {
    Ok(())
}

/// Save an Ed25519 seed key as hex with `0600` permissions on Unix.
pub fn save_ed25519_signing_key(path: &Path, key: &SigningKey) -> Result<(), DrypointError> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let hex_seed = format!("{}\n", hex::encode(key.to_bytes()));
    fs::write(path, hex_seed.as_bytes())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    }
    Ok(())
}

/// Load an Ed25519 seed key (32 raw bytes or 64-char hex) enforcing `0600` file permissions.
pub fn load_ed25519_signing_key(path: &Path) -> Result<SigningKey, DrypointError> {
    if !path.is_file() {
        return Err(DrypointError::NotFound(format!(
            "Ed25519 keyfile not found: {}",
            path.display()
        )));
    }
    enforce_keyfile_permissions(path)?;
    let raw = fs::read(path)?;
    if raw.len() == 32 {
        let arr: [u8; 32] = raw.try_into().expect("checked 32 bytes");
        return Ok(SigningKey::from_bytes(&arr));
    }
    let text = String::from_utf8(raw)
        .map_err(|e| DrypointError::InvalidSignature(format!("invalid UTF-8 keyfile: {e}")))?;
    let bytes = hex::decode(text.trim())
        .map_err(|e| DrypointError::InvalidSignature(format!("invalid Ed25519 key hex: {e}")))?;
    let arr: [u8; 32] = bytes.try_into().map_err(|_| {
        DrypointError::InvalidSignature("expected 32-byte Ed25519 seed".to_string())
    })?;
    Ok(SigningKey::from_bytes(&arr))
}

/// Sign arbitrary domain-separated bytes so downstream protocols (e.g. commit daemons) can
/// build custom wire messages without coupling `drypoint-gate` to external protocol schemas.
pub fn sign_domain_separated_bytes(
    domain_sep: &[u8],
    body: &[u8],
    signing_key: &SigningKey,
) -> String {
    let mut msg = Vec::with_capacity(domain_sep.len() + body.len());
    msg.extend_from_slice(domain_sep);
    msg.extend_from_slice(body);
    let sig: Signature = signing_key.sign(&msg);
    hex::encode(sig.to_bytes())
}

/// Build the deterministic canonical byte sequence signed for a `LeanParanoidPayload`.
pub fn canonical_attestation_message(
    payload: &LeanParanoidPayload,
) -> Result<Vec<u8>, DrypointError> {
    let json_bytes = serde_json::to_vec(payload)?;
    let mut msg = Vec::with_capacity(WITNESS_DOMAIN_SEP.len() + json_bytes.len());
    msg.extend_from_slice(WITNESS_DOMAIN_SEP);
    msg.extend_from_slice(&json_bytes);
    Ok(msg)
}

/// Sign a `ParanoidReport` into an open-standard Ed25519 `LeanParanoid` attestation.
/// Fails closed if verification did not pass or the negative canary was not verified.
pub fn sign_paranoid_attestation(
    witness_id: &str,
    signing_key: &SigningKey,
    report: &ParanoidReport,
    artifact_digest_hex: &str,
) -> Result<SignedWitnessAttestation, DrypointError> {
    validate_hex_32(artifact_digest_hex)?;
    validate_hex_32(&report.theorem_statements_blake3)?;
    if !report.passed || !report.canary_verified || report.verdicts.is_empty() {
        return Err(DrypointError::AttestationRejected(
            "cannot sign failed or unverified ParanoidReport".to_string(),
        ));
    }
    if report.theorems_checked.is_empty() {
        return Err(DrypointError::AttestationRejected(
            "cannot sign ParanoidReport with empty theorems_checked".to_string(),
        ));
    }
    if !report.verdicts.iter().all(|v| v.passed) {
        return Err(DrypointError::AttestationRejected(
            "one or more kernel verdicts did not pass".to_string(),
        ));
    }

    let payload = LeanParanoidPayload {
        schema: ATTESTATION_SCHEMA.to_string(),
        witness_id: witness_id.to_string(),
        role: WitnessRole::LeanParanoid,
        lean_version: report.lean_version.clone(),
        artifact_digest_hex: artifact_digest_hex.to_string(),
        comparator_blake3: report.comparator_blake3.clone(),
        solution_blake3: report.solution_blake3.clone(),
        challenge_blake3: report.challenge_blake3.clone(),
        canary_verified: report.canary_verified,
        theorems_checked: report.theorems_checked.clone(),
        theorem_statements_blake3: report.theorem_statements_blake3.clone(),
        axioms_observed: report.axioms_union.clone(),
        kernels_passed: report.verdicts.iter().map(|v| v.kernel).collect(),
    };

    let msg = canonical_attestation_message(&payload)?;
    let sig: Signature = signing_key.sign(&msg);
    let pubkey_hex = hex::encode(signing_key.verifying_key().to_bytes());
    Ok(SignedWitnessAttestation {
        payload,
        pubkey_hex,
        signature_hex: hex::encode(sig.to_bytes()),
    })
}

/// Fail-closed verification of a `SignedWitnessAttestation` against an optional pinned public key
/// and required kernel profile (`Paranoid` vs `OfficialOnly`).
pub fn verify_paranoid_attestation(
    att: &SignedWitnessAttestation,
    expected_pubkey_hex: Option<&str>,
    profile: VerificationProfile,
) -> Result<(), DrypointError> {
    if att.payload.schema != ATTESTATION_SCHEMA {
        return Err(DrypointError::AttestationRejected(format!(
            "unexpected schema '{}'",
            att.payload.schema
        )));
    }
    if !att.payload.canary_verified {
        return Err(DrypointError::AttestationRejected(
            "anti-vacuity canary was not verified".to_string(),
        ));
    }

    validate_hex_32(&att.payload.artifact_digest_hex)?;
    validate_hex_32(&att.payload.comparator_blake3)?;
    validate_hex_32(&att.payload.solution_blake3)?;
    validate_hex_32(&att.payload.theorem_statements_blake3)?;
    if att.payload.theorems_checked.is_empty() {
        return Err(DrypointError::AttestationRejected(
            "attestation recorded empty theorems_checked".to_string(),
        ));
    }
    if let Some(ch) = &att.payload.challenge_blake3 {
        validate_hex_32(ch)?;
    }

    let permitted: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();
    for ax in &att.payload.axioms_observed {
        if !permitted.contains(ax.as_str()) {
            return Err(DrypointError::AttestationRejected(format!(
                "disallowed axiom '{ax}' in attestation"
            )));
        }
    }

    let passed_set: BTreeSet<KernelKind> = att.payload.kernels_passed.iter().copied().collect();
    for req_kernel in profile.required_kernels() {
        if !passed_set.contains(&req_kernel) {
            return Err(DrypointError::AttestationRejected(format!(
                "missing required kernel verdict '{}'",
                req_kernel.as_str()
            )));
        }
    }

    let pk_bytes = validate_hex_32(&att.pubkey_hex)?;
    if let Some(pinned) = expected_pubkey_hex {
        let pinned_bytes = validate_hex_32(pinned)?;
        if pinned_bytes != pk_bytes {
            return Err(DrypointError::InvalidSignature(
                "attestation public key does not match pinned key".to_string(),
            ));
        }
    }

    let vk = VerifyingKey::from_bytes(&pk_bytes)
        .map_err(|e| DrypointError::InvalidSignature(format!("invalid Ed25519 pubkey: {e}")))?;
    let sig_bytes = hex::decode(att.signature_hex.trim())
        .map_err(|e| DrypointError::InvalidSignature(format!("invalid signature hex: {e}")))?;
    let sig_arr: [u8; 64] = sig_bytes.try_into().map_err(|v: Vec<u8>| {
        DrypointError::InvalidSignature(format!("expected 64 signature bytes, got {}", v.len()))
    })?;
    let sig = Signature::from_bytes(&sig_arr);
    let msg = canonical_attestation_message(&att.payload)?;
    vk.verify_strict(&msg, &sig)
        .map_err(|e| DrypointError::InvalidSignature(format!("Ed25519 verify failed: {e}")))?;
    Ok(())
}

/// Fail-closed check ensuring every required theorem name is present in `theorems_checked`.
pub fn check_expected_theorems(
    theorems_checked: &[String],
    expected_theorems: &[String],
) -> Result<(), DrypointError> {
    let checked: BTreeSet<&str> = theorems_checked.iter().map(String::as_str).collect();
    for expected in expected_theorems {
        if !checked.contains(expected.as_str()) {
            return Err(DrypointError::AttestationRejected(format!(
                "expected theorem '{expected}' missing from attestation theorems_checked: {theorems_checked:?}"
            )));
        }
    }
    Ok(())
}

/// Validate that a hex string encodes exactly 32 bytes with no surrounding whitespace.
fn validate_hex_32_strict(digest_hex: &str) -> Result<[u8; 32], DrypointError> {
    if digest_hex.len() != 64 || !digest_hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(DrypointError::InvalidDigest(format!(
            "expected 64-char hex digest, got length {}",
            digest_hex.len()
        )));
    }
    validate_hex_32(digest_hex)
}

fn durer_kernel_name(kernel: KernelKind) -> &'static str {
    match kernel {
        KernelKind::ConLeche => "con_leche",
        KernelKind::ConRon => "con_ron",
        other => other.as_str(),
    }
}

fn parse_durer_kernel_name(name: &str) -> Result<KernelKind, DrypointError> {
    match name.trim() {
        "con_leche" => Ok(KernelKind::ConLeche),
        "con_ron" => Ok(KernelKind::ConRon),
        other => other.parse(),
    }
}

/// Build the canonical byte message signed for `durer-lean-paranoid-v1`, matching Durer's
/// `canonical_lean_attestation_message` bit-for-bit (alphabetical JSON -> BLAKE3 hex -> domain sep).
pub fn canonical_durer_attestation_message(att: &ExternalLeanAttestation) -> Vec<u8> {
    let payload = serde_json::json!({
        "artifact_digest_hex": att.artifact_digest_hex,
        "axioms_used": att.axioms_used,
        "kernels_passed": att.kernels_passed,
        "lean_toolchain": att.lean_toolchain,
        "negative_canary_rejected": att.negative_canary_rejected,
        "overall_pass": att.overall_pass,
        "schema": att.schema,
        "solution_blake3_hex": att.solution_blake3_hex,
        "verifier_id": att.verifier_id,
        "verifier_pubkey_hex": att.verifier_pubkey_hex,
    });
    let digest = blake3_hex(payload.to_string().as_bytes());
    let mut msg = Vec::with_capacity(DURER_LEAN_PARANOID_DOMAIN_SEP.len() + digest.len());
    msg.extend_from_slice(DURER_LEAN_PARANOID_DOMAIN_SEP);
    msg.extend_from_slice(digest.as_bytes());
    msg
}

/// Sign a `ParanoidReport` into a Durer `v1.0` interoperable `durer-lean-paranoid-v1` attestation.
/// Fails closed if verification did not pass or the negative canary was not verified.
pub fn sign_durer_lean_attestation(
    verifier_id: &str,
    signing_key: &SigningKey,
    report: &ParanoidReport,
    artifact_digest_hex: &str,
) -> Result<ExternalLeanAttestation, DrypointError> {
    validate_hex_32_strict(artifact_digest_hex)?;
    validate_hex_32_strict(&report.solution_blake3)?;
    if !report.passed || !report.canary_verified || report.verdicts.is_empty() {
        return Err(DrypointError::AttestationRejected(
            "cannot sign failed or unverified ParanoidReport".to_string(),
        ));
    }
    if !report.verdicts.iter().all(|v| v.passed) {
        return Err(DrypointError::AttestationRejected(
            "one or more kernel verdicts did not pass".to_string(),
        ));
    }

    let verifier_pubkey_hex = hex::encode(signing_key.verifying_key().to_bytes());
    let mut att = ExternalLeanAttestation {
        schema: DURER_ATTESTATION_SCHEMA.to_string(),
        verifier_id: verifier_id.to_string(),
        verifier_pubkey_hex,
        lean_toolchain: report.lean_version.clone(),
        artifact_digest_hex: artifact_digest_hex.to_string(),
        solution_blake3_hex: report.solution_blake3.clone(),
        kernels_passed: report
            .verdicts
            .iter()
            .map(|v| durer_kernel_name(v.kernel).to_string())
            .collect(),
        axioms_used: report.axioms_union.clone(),
        negative_canary_rejected: report.canary_verified,
        overall_pass: report.passed,
        signature_hex: String::new(),
    };
    let msg = canonical_durer_attestation_message(&att);
    let sig: Signature = signing_key.sign(&msg);
    att.signature_hex = hex::encode(sig.to_bytes());
    Ok(att)
}

/// Fail-closed verification of a Durer `v1.0` `ExternalLeanAttestation` (`durer-lean-paranoid-v1`)
/// against an optional pinned public key and required kernel profile.
pub fn verify_durer_lean_attestation(
    att: &ExternalLeanAttestation,
    expected_pubkey_hex: Option<&str>,
    profile: VerificationProfile,
) -> Result<(), DrypointError> {
    if att.schema != DURER_ATTESTATION_SCHEMA {
        return Err(DrypointError::AttestationRejected(format!(
            "unexpected schema '{}'",
            att.schema
        )));
    }
    if !att.overall_pass {
        return Err(DrypointError::AttestationRejected(
            "external attestation recorded overall_pass=false".to_string(),
        ));
    }
    if !att.negative_canary_rejected {
        return Err(DrypointError::AttestationRejected(
            "external attestation failed negative_canary_rejected check".to_string(),
        ));
    }
    if att.kernels_passed.is_empty() {
        return Err(DrypointError::AttestationRejected(
            "external attestation recorded zero passing kernels".to_string(),
        ));
    }

    validate_hex_32_strict(&att.artifact_digest_hex)?;
    validate_hex_32_strict(&att.solution_blake3_hex)?;

    let permitted: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();
    for ax in &att.axioms_used {
        if !permitted.contains(ax.as_str()) {
            return Err(DrypointError::AttestationRejected(format!(
                "disallowed axiom '{ax}' in attestation"
            )));
        }
    }

    let mut passed_set = BTreeSet::new();
    for name in &att.kernels_passed {
        passed_set.insert(parse_durer_kernel_name(name)?);
    }
    for req_kernel in profile.required_kernels() {
        if !passed_set.contains(&req_kernel) {
            return Err(DrypointError::AttestationRejected(format!(
                "missing required kernel verdict '{}'",
                req_kernel.as_str()
            )));
        }
    }

    let pk_bytes = validate_hex_32_strict(&att.verifier_pubkey_hex)?;
    if let Some(pinned) = expected_pubkey_hex {
        let pinned_bytes = validate_hex_32(pinned)?;
        if pinned_bytes != pk_bytes {
            return Err(DrypointError::InvalidSignature(
                "attestation public key does not match pinned key".to_string(),
            ));
        }
    }

    let vk = VerifyingKey::from_bytes(&pk_bytes)
        .map_err(|e| DrypointError::InvalidSignature(format!("invalid Ed25519 pubkey: {e}")))?;
    let sig_bytes = hex::decode(att.signature_hex.trim())
        .map_err(|e| DrypointError::InvalidSignature(format!("invalid signature hex: {e}")))?;
    let sig_arr: [u8; 64] = sig_bytes.try_into().map_err(|v: Vec<u8>| {
        DrypointError::InvalidSignature(format!("expected 64 signature bytes, got {}", v.len()))
    })?;
    let sig = Signature::from_bytes(&sig_arr);
    let msg = canonical_durer_attestation_message(att);
    vk.verify_strict(&msg, &sig)
        .map_err(|e| DrypointError::InvalidSignature(format!("Ed25519 verify failed: {e}")))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::KernelVerdict;
    use crate::sandbox::ConfinementMode;
    use std::collections::BTreeMap;

    fn sample_report(kernels: Vec<KernelKind>) -> ParanoidReport {
        let verdicts = kernels
            .into_iter()
            .map(|k| KernelVerdict {
                kernel: k,
                passed: true,
                elapsed_ms: 5,
                axioms_observed: BTreeMap::new(),
                detail: "ok".to_string(),
            })
            .collect();
        ParanoidReport {
            lean_version: "leanprover/lean4:v4.36.0".to_string(),
            profile: VerificationProfile::Paranoid,
            confinement: ConfinementMode::DevUnconfined,
            comparator_blake3: blake3_hex(b"comp"),
            solution_blake3: blake3_hex(b"sol"),
            challenge_blake3: Some(blake3_hex(b"chal")),
            static_violations: Vec::new(),
            comparator_violations: Vec::new(),
            canary_verified: true,
            theorems_checked: vec!["ok".to_string()],
            theorem_statements_blake3: blake3_hex(b"{\"ok\":\"theorem ok : True\"}"),
            axioms_union: vec!["propext".to_string()],
            verdicts,
            passed: true,
        }
    }

    #[test]
    fn signs_and_verifies_and_detects_tampering() {
        let sk = generate_ed25519_signing_key().unwrap();
        let report = sample_report(VerificationProfile::Paranoid.required_kernels());
        let artifact = blake3_hex(b"weights");
        let mut att = sign_paranoid_attestation("witness-1", &sk, &report, &artifact).unwrap();

        verify_paranoid_attestation(&att, Some(&att.pubkey_hex), VerificationProfile::Paranoid)
            .unwrap();

        att.payload.canary_verified = false;
        assert!(verify_paranoid_attestation(&att, None, VerificationProfile::Paranoid).is_err());

        att.payload.canary_verified = true;
        att.payload.axioms_observed.push("sorryAx".to_string());
        assert!(verify_paranoid_attestation(&att, None, VerificationProfile::Paranoid).is_err());

        att.payload.axioms_observed.pop();
        att.payload.theorems_checked.push("injected".to_string());
        assert!(verify_paranoid_attestation(&att, None, VerificationProfile::Paranoid).is_err());

        att.payload.theorems_checked.pop();
        att.payload.theorem_statements_blake3 = blake3_hex(b"tampered");
        assert!(verify_paranoid_attestation(&att, None, VerificationProfile::Paranoid).is_err());

        assert!(
            check_expected_theorems(&["ok".to_string()], &["ok".to_string()]).is_ok()
        );
        assert!(
            check_expected_theorems(&["ok".to_string()], &["candidate_commit_safe".to_string()])
                .is_err()
        );
    }

    #[test]
    fn durer_v1_attestation_matches_canonical_wire_format_and_fails_closed() {
        let sk = generate_ed25519_signing_key().unwrap();
        let report = sample_report(VerificationProfile::Paranoid.required_kernels());
        let artifact = blake3_hex(b"adapter-weights");
        let att = sign_durer_lean_attestation("drypoint-v0.3", &sk, &report, &artifact).unwrap();

        assert_eq!(att.schema, "durer-lean-paranoid-v1");
        assert_eq!(
            att.kernels_passed,
            vec![
                "lean4_official",
                "nanoda",
                "lean4lean",
                "con_leche",
                "con_ron"
            ]
        );
        assert_eq!(att.solution_blake3_hex, report.solution_blake3);
        assert!(att.negative_canary_rejected);
        assert!(att.overall_pass);

        // Independently recompute Durer's exact canonical message bytes.
        let expected_json = format!(
            "{{\"artifact_digest_hex\":{},\"axioms_used\":{},\"kernels_passed\":{},\"lean_toolchain\":{},\"negative_canary_rejected\":true,\"overall_pass\":true,\"schema\":\"durer-lean-paranoid-v1\",\"solution_blake3_hex\":{},\"verifier_id\":{},\"verifier_pubkey_hex\":{}}}",
            serde_json::to_string(&att.artifact_digest_hex).unwrap(),
            serde_json::to_string(&att.axioms_used).unwrap(),
            serde_json::to_string(&att.kernels_passed).unwrap(),
            serde_json::to_string(&att.lean_toolchain).unwrap(),
            serde_json::to_string(&att.solution_blake3_hex).unwrap(),
            serde_json::to_string(&att.verifier_id).unwrap(),
            serde_json::to_string(&att.verifier_pubkey_hex).unwrap(),
        );
        let expected_digest = blake3_hex(expected_json.as_bytes());
        let mut expected_msg = b"durer-lean-paranoid-v1:".to_vec();
        expected_msg.extend_from_slice(expected_digest.as_bytes());
        assert_eq!(canonical_durer_attestation_message(&att), expected_msg);

        // Strict round-trip JSON check (no extra fields).
        let json_str = serde_json::to_string_pretty(&att).unwrap();
        let decoded: ExternalLeanAttestation = serde_json::from_str(&json_str).unwrap();
        verify_durer_lean_attestation(
            &decoded,
            Some(&att.verifier_pubkey_hex),
            VerificationProfile::Paranoid,
        )
        .unwrap();

        // Tampering any field or adding disallowed axiom fails closed.
        let mut bad = decoded.clone();
        bad.negative_canary_rejected = false;
        assert!(verify_durer_lean_attestation(&bad, None, VerificationProfile::Paranoid).is_err());

        let mut bad_ax = decoded.clone();
        bad_ax.axioms_used.push("sorryAx".to_string());
        assert!(
            verify_durer_lean_attestation(&bad_ax, None, VerificationProfile::Paranoid).is_err()
        );

        let mut bad_len = decoded;
        bad_len.artifact_digest_hex = format!(" {} ", bad_len.artifact_digest_hex);
        assert!(
            verify_durer_lean_attestation(&bad_len, None, VerificationProfile::Paranoid).is_err()
        );
    }
}
