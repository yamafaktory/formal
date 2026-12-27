//! What the tests of the runner share.

use std::{
    ffi::OsString,
    path::{
        Path,
        PathBuf,
    },
    time::Duration,
};

use super::Runner;
use crate::{
    paths::Paths,
    sandbox::{
        Mode,
        Sandbox,
    },
    toolchain::Toolchain,
};

pub(super) fn runner(home: &Path) -> Runner {
    let paths = Paths::under(home.to_path_buf());
    let toolchain = Toolchain::new(
        PathBuf::from("/nonexistent/elan"),
        &OsString::from("/nonexistent"),
    );
    let sandbox = Sandbox::new(Mode::Off, None, &paths, &toolchain);
    Runner::new(paths, toolchain, sandbox, Duration::from_secs(5))
}
