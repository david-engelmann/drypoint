use std::fs::OpenOptions;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::error::DrypointError;

/// Minimum required Linux Landlock ABI version (ABI >= 4 adds IoctlDev and network scoping).
pub const MIN_LANDLOCK_ABI: u32 = 4;

/// Confinement enforcement policy for out-of-process Lean kernel replay.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ConfinementMode {
    /// Fail-closed Linux confinement via Landlock ABI >= 4 + unshared `bwrap`.
    StrictLinux,
    /// Explicit local development bypass (e.g. macOS host or pre-confined container).
    DevUnconfined,
}

/// Reject `--best-effort` flags fail-closed with `DrypointError::BestEffortForbidden`.
pub fn reject_best_effort(best_effort: bool) -> Result<(), DrypointError> {
    if best_effort {
        return Err(DrypointError::BestEffortForbidden);
    }
    Ok(())
}

/// Validate detected Landlock ABI version strictly without any best-effort fallback.
pub fn validate_abi_version(detected: Option<u32>) -> Result<u32, DrypointError> {
    match detected {
        None => Err(DrypointError::LandlockUnavailable {
            required: MIN_LANDLOCK_ABI,
        }),
        Some(abi) if abi < MIN_LANDLOCK_ABI => Err(DrypointError::LandlockAbiTooLow {
            detected: abi,
            required: MIN_LANDLOCK_ABI,
        }),
        Some(abi) => Ok(abi),
    }
}

/// Pre-flight canary: attempt to create a file outside `--rw` bounds and require `EACCES`/`EROFS`/`EPERM`.
pub fn run_preflight_eacces_canary(denied_path: &Path) -> Result<(), DrypointError> {
    match OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(denied_path)
    {
        Ok(_) => {
            let _ = std::fs::remove_file(denied_path);
            Err(DrypointError::CanaryEscapeDetected(
                denied_path.display().to_string(),
            ))
        }
        Err(err)
            if err.kind() == ErrorKind::PermissionDenied
                || err.raw_os_error() == Some(libc::EACCES)
                || err.raw_os_error() == Some(libc::EROFS)
                || err.raw_os_error() == Some(libc::EPERM) =>
        {
            Ok(())
        }
        Err(err) => Err(DrypointError::Io(err)),
    }
}

#[cfg(target_os = "linux")]
pub fn query_kernel_landlock_abi() -> Option<u32> {
    const SYS_LANDLOCK_CREATE_RULESET: libc::c_long = 444;
    const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1 << 0;
    let rc = unsafe {
        libc::syscall(
            SYS_LANDLOCK_CREATE_RULESET,
            std::ptr::null::<libc::c_void>(),
            0usize,
            LANDLOCK_CREATE_RULESET_VERSION,
        )
    };
    if rc < 0 { None } else { Some(rc as u32) }
}

/// Query kernel Landlock ABI version (always `None` outside Linux).
#[cfg(not(target_os = "linux"))]
pub fn query_kernel_landlock_abi() -> Option<u32> {
    None
}

/// Apply a fail-closed Linux Landlock ABI >= 4 ruleset restricting filesystem and TCP access.
#[cfg(target_os = "linux")]
pub fn apply_landlock_ruleset(
    ro_paths: &[PathBuf],
    rw_paths: &[PathBuf],
) -> Result<u32, DrypointError> {
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::OsStrExt;

    const SYS_LANDLOCK_CREATE_RULESET: libc::c_long = 444;
    const SYS_LANDLOCK_ADD_RULE: libc::c_long = 445;
    const SYS_LANDLOCK_RESTRICT_SELF: libc::c_long = 446;
    const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;

    const ACCESS_FS_READ_FILE: u64 = 1 << 2;
    const ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
    const ACCESS_FS_READ: u64 = (1 << 2) | (1 << 3) | (1 << 13);
    const ACCESS_FS_EXEC: u64 = 1 << 0;
    const ACCESS_FS_WRITE: u64 = (1 << 1)
        | (1 << 4)
        | (1 << 5)
        | (1 << 6)
        | (1 << 7)
        | (1 << 8)
        | (1 << 9)
        | (1 << 10)
        | (1 << 11)
        | (1 << 12);

    #[repr(C)]
    struct RulesetAttr {
        handled_access_fs: u64,
        handled_access_net: u64,
        scoped: u64,
    }

    #[repr(C, packed)]
    struct PathBeneathAttr {
        allowed_access: u64,
        parent_fd: i32,
    }

    let abi = validate_abi_version(query_kernel_landlock_abi())?;

    let attr = RulesetAttr {
        handled_access_fs: ACCESS_FS_EXEC | ACCESS_FS_READ | ACCESS_FS_WRITE,
        handled_access_net: (1 << 0) | (1 << 1),
        scoped: 0,
    };

    let ruleset_fd = unsafe {
        libc::syscall(
            SYS_LANDLOCK_CREATE_RULESET,
            &attr as *const RulesetAttr,
            std::mem::size_of::<RulesetAttr>(),
            0u32,
        )
    };
    if ruleset_fd < 0 {
        return Err(DrypointError::Io(std::io::Error::last_os_error()));
    }
    let ruleset_fd = ruleset_fd as i32;

    let add_path_rule = |path: &Path, access: u64| -> Result<(), DrypointError> {
        let c_path = std::ffi::CString::new(path.as_os_str().as_bytes())
            .map_err(|_| DrypointError::InvalidInput("interior NUL in path".to_string()))?;
        let fd = unsafe { libc::open(c_path.as_ptr(), libc::O_PATH | libc::O_CLOEXEC) };
        if fd < 0 {
            return Err(DrypointError::Io(std::io::Error::last_os_error()));
        }
        let rule = PathBeneathAttr {
            allowed_access: access,
            parent_fd: fd,
        };
        let rc = unsafe {
            libc::syscall(
                SYS_LANDLOCK_ADD_RULE,
                ruleset_fd,
                LANDLOCK_RULE_PATH_BENEATH,
                &rule as *const PathBeneathAttr,
                0u32,
            )
        };
        unsafe { libc::close(fd) };
        if rc < 0 {
            return Err(DrypointError::Io(std::io::Error::last_os_error()));
        }
        Ok(())
    };

    for p in ro_paths {
        if p.exists() {
            let flags = if p.is_dir() {
                ACCESS_FS_READ | ACCESS_FS_EXEC
            } else {
                ACCESS_FS_READ_FILE | ACCESS_FS_EXEC
            };
            add_path_rule(p, flags)?;
        }
    }
    for p in rw_paths {
        if p.exists() {
            let flags = if p.is_dir() {
                ACCESS_FS_READ | ACCESS_FS_EXEC | ACCESS_FS_WRITE
            } else {
                ACCESS_FS_READ_FILE | ACCESS_FS_WRITE_FILE
            };
            add_path_rule(p, flags)?;
        }
    }

    let nnp = unsafe { libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) };
    if nnp != 0 {
        unsafe { libc::close(ruleset_fd) };
        return Err(DrypointError::Io(std::io::Error::last_os_error()));
    }

    let restrict = unsafe { libc::syscall(SYS_LANDLOCK_RESTRICT_SELF, ruleset_fd, 0u32) };
    let _ = ruleset_fd.as_raw_fd();
    unsafe { libc::close(ruleset_fd) };
    if restrict < 0 {
        return Err(DrypointError::Io(std::io::Error::last_os_error()));
    }
    Ok(abi)
}

/// Apply Landlock ruleset (always returns `UnsupportedPlatform` outside Linux).
#[cfg(not(target_os = "linux"))]
pub fn apply_landlock_ruleset(
    _ro_paths: &[PathBuf],
    _rw_paths: &[PathBuf],
) -> Result<u32, DrypointError> {
    Err(DrypointError::UnsupportedPlatform)
}

/// Bubblewrap invocation specification enforcing unshared PID/net/IPC namespaces and clean environment.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BwrapCommandSpec {
    pub ro_binds: Vec<(PathBuf, PathBuf)>,
    pub rw_binds: Vec<(PathBuf, PathBuf)>,
    pub env_vars: Vec<(String, String)>,
    pub chdir: PathBuf,
    pub command: Vec<String>,
}

impl BwrapCommandSpec {
    /// Render deterministic `bwrap` CLI arguments.
    pub fn build_args(&self) -> Vec<String> {
        let mut args = vec![
            "--unshare-pid".to_string(),
            "--unshare-net".to_string(),
            "--unshare-ipc".to_string(),
            "--new-session".to_string(),
            "--die-with-parent".to_string(),
            "--clearenv".to_string(),
            "--proc".to_string(),
            "/proc".to_string(),
            "--dev".to_string(),
            "/dev".to_string(),
            "--tmpfs".to_string(),
            "/tmp".to_string(),
        ];

        for (src, dst) in &self.ro_binds {
            args.push("--ro-bind".to_string());
            args.push(src.display().to_string());
            args.push(dst.display().to_string());
        }
        for (src, dst) in &self.rw_binds {
            args.push("--bind".to_string());
            args.push(src.display().to_string());
            args.push(dst.display().to_string());
        }
        for (k, v) in &self.env_vars {
            args.push("--setenv".to_string());
            args.push(k.clone());
            args.push(v.clone());
        }

        args.push("--chdir".to_string());
        args.push(self.chdir.display().to_string());
        args.push("--".to_string());
        args.extend(self.command.iter().cloned());
        args
    }
}

/// Locate an executable by bare name on `PATH`.
pub fn find_binary_on_path(name: &str) -> Option<PathBuf> {
    let path_env = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_env) {
        let cand = dir.join(name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Verify strict Linux confinement readiness (`Landlock ABI >= 4` and `bwrap` available).
pub fn verify_strict_confinement_ready() -> Result<u32, DrypointError> {
    #[cfg(not(target_os = "linux"))]
    {
        Err(DrypointError::UnsupportedPlatform)
    }
    #[cfg(target_os = "linux")]
    {
        let abi = validate_abi_version(query_kernel_landlock_abi())?;
        if find_binary_on_path("bwrap").is_none() {
            return Err(DrypointError::NotFound(
                "bwrap executable not found on PATH for strict Linux confinement".to_string(),
            ));
        }
        Ok(abi)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn enforces_fail_closed_abi_and_bans_best_effort() {
        assert!(reject_best_effort(false).is_ok());
        assert!(matches!(
            reject_best_effort(true),
            Err(DrypointError::BestEffortForbidden)
        ));
        assert!(validate_abi_version(None).is_err());
        assert!(validate_abi_version(Some(3)).is_err());
        assert_eq!(validate_abi_version(Some(4)).unwrap(), 4);
    }

    #[test]
    fn renders_unshared_bwrap_args_and_canary_detects_writable_path() {
        let spec = BwrapCommandSpec {
            ro_binds: vec![(PathBuf::from("/usr"), PathBuf::from("/usr"))],
            rw_binds: vec![(PathBuf::from("/work"), PathBuf::from("/work"))],
            env_vars: vec![("PATH".to_string(), "/usr/bin".to_string())],
            chdir: PathBuf::from("/work"),
            command: vec!["lean".to_string(), "--version".to_string()],
        };
        let args = spec.build_args();
        assert!(args.contains(&"--unshare-net".to_string()));
        assert!(args.contains(&"--clearenv".to_string()));
        assert!(args.contains(&"--die-with-parent".to_string()));

        let dir = tempdir().unwrap();
        let writable = dir.path().join("canary.txt");
        let err = run_preflight_eacces_canary(&writable).unwrap_err();
        assert_eq!(err.code(), "CANARY_ESCAPE_DETECTED");
        assert!(!writable.exists());
    }
}
