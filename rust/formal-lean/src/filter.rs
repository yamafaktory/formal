//! The system calls that a confined process cannot make on Linux.
//!
//! bubblewrap hides files and the network, but its process still talks to the whole kernel.
//! This filter refuses what neither Lean nor a program needs and what has reached deep into
//! the kernel before. The list follows the default profile of Docker, which refuses them too.

use std::{
    fs::File,
    io::Write,
    os::fd::AsRawFd,
    sync::OnceLock,
};

use libc::c_long;

const LOAD: u16 = 0x20;
const EQUALS: u16 = 0x15;
const AT_LEAST: u16 = 0x35;
const ANY_BIT: u16 = 0x45;
const ANSWER: u16 = 0x06;

const ALLOW: u32 = 0x7fff_0000;
const REFUSE: u32 = 0x0005_0000;

const NUMBER: u32 = 0;
const ARCHITECTURE: u32 = 4;
const FIRST_ARGUMENT: u32 = 16;

#[cfg(target_arch = "x86_64")]
const NATIVE: u32 = 0xc000_003e;
#[cfg(target_arch = "aarch64")]
const NATIVE: u32 = 0xc000_00b7;

const X32: u32 = 0x4000_0000;

const NAMESPACES: libc::c_int = libc::CLONE_NEWNS
    | libc::CLONE_NEWCGROUP
    | libc::CLONE_NEWUTS
    | libc::CLONE_NEWIPC
    | libc::CLONE_NEWUSER
    | libc::CLONE_NEWPID
    | libc::CLONE_NEWNET;

const FAMILIES: [libc::c_int; 4] = [
    libc::AF_UNIX,
    libc::AF_INET,
    libc::AF_INET6,
    libc::AF_NETLINK,
];

const UNKNOWN: [c_long; 4] = [
    libc::SYS_io_uring_setup,
    libc::SYS_io_uring_enter,
    libc::SYS_io_uring_register,
    libc::SYS_clone3,
];

const FORBIDDEN: [c_long; 31] = [
    libc::SYS_acct,
    libc::SYS_add_key,
    libc::SYS_bpf,
    libc::SYS_delete_module,
    libc::SYS_fanotify_init,
    libc::SYS_finit_module,
    libc::SYS_fsconfig,
    libc::SYS_fsmount,
    libc::SYS_fsopen,
    libc::SYS_fspick,
    libc::SYS_init_module,
    libc::SYS_kcmp,
    libc::SYS_kexec_file_load,
    libc::SYS_kexec_load,
    libc::SYS_keyctl,
    libc::SYS_mount,
    libc::SYS_mount_setattr,
    libc::SYS_move_mount,
    libc::SYS_move_pages,
    libc::SYS_open_by_handle_at,
    libc::SYS_open_tree,
    libc::SYS_perf_event_open,
    libc::SYS_pivot_root,
    libc::SYS_quotactl,
    libc::SYS_reboot,
    libc::SYS_request_key,
    libc::SYS_setns,
    libc::SYS_swapon,
    libc::SYS_umount2,
    libc::SYS_unshare,
    libc::SYS_userfaultfd,
];

struct Step {
    code: u16,
    then: u8,
    otherwise: u8,
    value: u32,
}

fn load(at: u32) -> Step {
    Step {
        code: LOAD,
        then: 0,
        otherwise: 0,
        value: at,
    }
}

fn test(code: u16, value: u32, then: u8, otherwise: u8) -> Step {
    Step {
        code,
        then,
        otherwise,
        value,
    }
}

fn answer(value: u32) -> Step {
    Step {
        code: ANSWER,
        then: 0,
        otherwise: 0,
        value,
    }
}

fn refuse(error: libc::c_int) -> Step {
    answer(REFUSE | error.cast_unsigned())
}

fn number(call: c_long) -> u32 {
    u32::try_from(call).expect("a system call has a small number")
}

fn steps() -> Vec<Step> {
    let mut steps = vec![
        load(ARCHITECTURE),
        test(EQUALS, NATIVE, 1, 0),
        refuse(libc::ENOSYS),
        load(NUMBER),
        test(AT_LEAST, X32, 0, 1),
        refuse(libc::ENOSYS),
    ];
    let refused = UNKNOWN
        .iter()
        .map(|call| (*call, libc::ENOSYS))
        .chain(FORBIDDEN.iter().map(|call| (*call, libc::EPERM)));
    for (call, error) in refused {
        steps.extend([test(EQUALS, number(call), 0, 1), refuse(error)]);
    }
    steps.extend([
        test(EQUALS, number(libc::SYS_clone), 0, 4),
        load(FIRST_ARGUMENT),
        test(ANY_BIT, NAMESPACES.cast_unsigned(), 0, 1),
        refuse(libc::EPERM),
        answer(ALLOW),
        test(EQUALS, number(libc::SYS_socket), 1, 0),
        answer(ALLOW),
        load(FIRST_ARGUMENT),
    ]);
    for family in FAMILIES {
        steps.extend([test(EQUALS, family.cast_unsigned(), 0, 1), answer(ALLOW)]);
    }
    steps.push(refuse(libc::EAFNOSUPPORT));
    steps
}

fn program() -> Vec<u8> {
    steps()
        .iter()
        .flat_map(|step| {
            let mut bytes = [0; 8];
            bytes[..2].copy_from_slice(&step.code.to_ne_bytes());
            bytes[2] = step.then;
            bytes[3] = step.otherwise;
            bytes[4..].copy_from_slice(&step.value.to_ne_bytes());
            bytes
        })
        .collect()
}

fn written() -> std::io::Result<File> {
    let mut file = tempfile::tempfile()?;
    file.write_all(&program())?;
    Ok(file)
}

pub(crate) fn path() -> &'static str {
    static FILTER: OnceLock<(Option<File>, String)> = OnceLock::new();
    let (_, path) = FILTER.get_or_init(|| match written() {
        Ok(file) => {
            let path = format!("/proc/{}/fd/{}", std::process::id(), file.as_raw_fd());
            (Some(file), path)
        }
        Err(error) => (None, format!("/formal has no system call filter: {error}")),
    });
    path
}
