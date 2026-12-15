use thiserror::Error;

/// Errors returned by the `drypoint-gate` static scanner, sandbox, multi-kernel runner, and Ed25519 verifier.
#[derive(Debug, Error)]
pub enum DrypointError {
    #[error("static formal gate violation: {0}")]
    StaticGate(String),

    #[error("comparator configuration audit failed: {0}")]
    ComparatorAudit(String),

    #[error("invalid numerical input or certificate bound: {0}")]
    InvalidInput(String),

    #[error("required file or tool not found: {0}")]
    NotFound(String),

    #[error("invalid BLAKE3 hex digest: {0}")]
    InvalidDigest(String),

    #[error("invalid Ed25519 signature or keyfile: {0}")]
    InvalidSignature(String),

    #[error("insecure keyfile permissions on {path}: mode {mode:#o} allows group/world access")]
    InsecureKeyPermissions { path: String, mode: u32 },

    #[error("--best-effort confinement fallback is explicitly forbidden")]
    BestEffortForbidden,

    #[error("Linux Landlock ABI >= {required} is required (kernel unavailable)")]
    LandlockUnavailable { required: u32 },

    #[error("Linux Landlock ABI {detected} is below required ABI {required}")]
    LandlockAbiTooLow { detected: u32, required: u32 },

    #[error("pre-flight sandbox canary failed: path {0} was unexpectedly writable")]
    CanaryEscapeDetected(String),

    #[error(
        "strict Linux confinement requires Linux Landlock >= 4 and bwrap; pass explicit dev override if running offline on macOS"
    )]
    UnsupportedPlatform,

    #[error("kernel verification failed ({kernel}): {detail}")]
    KernelVerificationFailed { kernel: String, detail: String },

    #[error("attestation verification failed: {0}")]
    AttestationRejected(String),

    #[error("prover backend error: {0}")]
    ProverBackend(String),

    #[error("JSON serialization/deserialization failed: {0}")]
    Json(#[from] serde_json::Error),

    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
}

impl DrypointError {
    /// Stable machine-readable error code suitable for CLI diagnostics and downstream gating.
    pub fn code(&self) -> &'static str {
        match self {
            Self::StaticGate(_) => "STATIC_GATE_FAILED",
            Self::ComparatorAudit(_) => "COMPARATOR_AUDIT_FAILED",
            Self::InvalidInput(_) => "INVALID_INPUT",
            Self::NotFound(_) => "NOT_FOUND",
            Self::InvalidDigest(_) => "INVALID_DIGEST",
            Self::InvalidSignature(_) => "INVALID_SIGNATURE",
            Self::InsecureKeyPermissions { .. } => "INSECURE_KEY_PERMISSIONS",
            Self::BestEffortForbidden => "BEST_EFFORT_FORBIDDEN",
            Self::LandlockUnavailable { .. } => "LANDLOCK_UNAVAILABLE",
            Self::LandlockAbiTooLow { .. } => "LANDLOCK_ABI_TOO_LOW",
            Self::CanaryEscapeDetected(_) => "CANARY_ESCAPE_DETECTED",
            Self::UnsupportedPlatform => "UNSUPPORTED_PLATFORM",
            Self::KernelVerificationFailed { .. } => "KERNEL_VERIFICATION_FAILED",
            Self::AttestationRejected(_) => "ATTESTATION_REJECTED",
            Self::ProverBackend(_) => "PROVER_BACKEND_ERROR",
            Self::Json(_) => "INVALID_JSON",
            Self::Io(_) => "IO_ERROR",
        }
    }
}
