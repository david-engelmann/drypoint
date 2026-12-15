use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use serde::{Deserialize, Serialize};

use crate::comparator::{KernelKind, PERMITTED_AXIOMS, VerificationProfile};
use crate::error::DrypointError;
use crate::kernel::ParanoidReport;

/// Schema identifier for open-standard `drypoint` witness attestations.
pub const ATTESTATION_SCHEMA: &str = "drypoint-lean-paranoid-v1";

/// Domain separator prefixed to canonical bytes signed by `LeanParanoid` witnesses.
pub const WITNESS_DOMAIN_SEP: &[u8] = b"DRYPOINT-WITNESS-V1\0";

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
    }
}
