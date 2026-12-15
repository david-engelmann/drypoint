//! Umbrella crate re-exporting `drypoint_gate` for downstream formal ML verification pipelines.
//!
//! # Example
//!
//! ```rust
//! use drypoint::{CommitEnvelopeCert, MatrixF32, verify_commit_envelope_numerics};
//!
//! let cert = CommitEnvelopeCert::default();
//! let w = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
//! let d = MatrixF32::new(2, 2, vec![0.0, 0.0, 0.0, 0.0]).unwrap();
//! let k = MatrixF32::new(2, 2, vec![1.0, 0.0, 0.0, 1.0]).unwrap();
//! let bad = MatrixF32::new(2, 2, vec![0.5, 0.0, 0.0, 0.5]).unwrap();
//! let audit = verify_commit_envelope_numerics(&cert, &w, &d, &k, &bad, 0.04, None, None).unwrap();
//! assert!(audit.passed);
//! ```

pub use drypoint_gate::*;
