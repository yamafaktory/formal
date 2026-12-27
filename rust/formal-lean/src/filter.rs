//! The system calls that a confined process cannot make on Linux.
//!
//! bubblewrap hides files and the network, but its process still talks to the whole kernel.
//! This filter refuses calls that neither Lean nor a program needs and that reach deep into the
//! kernel. Docker's default profile refuses them too.

use std::{
    fs::File,
    io::Write,
    os::fd::AsRawFd,
    sync::OnceLock,
};

use libc::{
    SECCOMP_RET_ALLOW,
    SECCOMP_RET_ERRNO,
    c_long,
};
use rustix::fs::{
    MemfdFlags,
    SealFlags,
    fcntl_add_seals,
    memfd_create,
};

const LOAD: u32 = libc::BPF_LD | libc::BPF_W | libc::BPF_ABS;
const EQUALS: u32 = libc::BPF_JMP | libc::BPF_JEQ | libc::BPF_K;
const AT_LEAST: u32 = libc::BPF_JMP | libc::BPF_JGE | libc::BPF_K;
const ANY_BIT: u32 = libc::BPF_JMP | libc::BPF_JSET | libc::BPF_K;
const ANSWER: u32 = libc::BPF_RET | libc::BPF_K;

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

const OPEN_TREE_ATTR: c_long = 467;

#[cfg(target_arch = "x86_64")]
const KEXEC_FILE_LOAD: c_long = 320;
#[cfg(target_arch = "aarch64")]
const KEXEC_FILE_LOAD: c_long = 294;

const FORBIDDEN: [c_long; 32] = [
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
    KEXEC_FILE_LOAD,
    libc::SYS_kexec_load,
    libc::SYS_keyctl,
    libc::SYS_mount,
    libc::SYS_mount_setattr,
    libc::SYS_move_mount,
    libc::SYS_move_pages,
    libc::SYS_open_by_handle_at,
    libc::SYS_open_tree,
    OPEN_TREE_ATTR,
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
    code: u32,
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

fn test(code: u32, value: u32, then: u8, otherwise: u8) -> Step {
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
    answer(SECCOMP_RET_ERRNO | error.cast_unsigned())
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
        answer(SECCOMP_RET_ALLOW),
        test(EQUALS, number(libc::SYS_socket), 2, 0),
        test(EQUALS, number(libc::SYS_socketpair), 1, 0),
        answer(SECCOMP_RET_ALLOW),
        load(FIRST_ARGUMENT),
    ]);
    for family in FAMILIES {
        steps.extend([
            test(EQUALS, family.cast_unsigned(), 0, 1),
            answer(SECCOMP_RET_ALLOW),
        ]);
    }
    steps.push(refuse(libc::EAFNOSUPPORT));
    steps
}

fn program() -> Vec<u8> {
    steps()
        .iter()
        .flat_map(|step| {
            let mut bytes = [0; 8];
            let code = u16::try_from(step.code).expect("an operation has a small code");
            bytes[..2].copy_from_slice(&code.to_ne_bytes());
            bytes[2] = step.then;
            bytes[3] = step.otherwise;
            bytes[4..].copy_from_slice(&step.value.to_ne_bytes());
            bytes
        })
        .collect()
}

fn written() -> std::io::Result<File> {
    let mut file = File::from(memfd_create(
        "formal-filter",
        MemfdFlags::CLOEXEC | MemfdFlags::ALLOW_SEALING,
    )?);
    file.write_all(&program())?;
    fcntl_add_seals(
        &file,
        SealFlags::WRITE | SealFlags::GROW | SealFlags::SHRINK | SealFlags::SEAL,
    )?;
    Ok(file)
}

pub(crate) fn path() -> std::io::Result<String> {
    static FILTER: OnceLock<File> = OnceLock::new();
    let file = if let Some(file) = FILTER.get() {
        file
    } else {
        let file = written()?;
        FILTER.get_or_init(|| file)
    };
    Ok(format!(
        "/proc/{}/fd/{}",
        std::process::id(),
        file.as_raw_fd()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn judged(architecture: u32, call: u32, argument: u64) -> u32 {
        let steps = steps();
        let low = u32::try_from(argument & 0xffff_ffff).expect("half a word");
        let (mut at, mut held) = (0, 0);
        loop {
            let step = &steps[at];
            at += 1;
            let jump = |holds: bool| usize::from(if holds { step.then } else { step.otherwise });
            match step.code {
                LOAD => {
                    held = match step.value {
                        NUMBER => call,
                        ARCHITECTURE => architecture,
                        FIRST_ARGUMENT => low,
                        other => panic!("nothing is read at {other}"),
                    };
                }
                EQUALS => at += jump(held == step.value),
                AT_LEAST => at += jump(held >= step.value),
                ANY_BIT => at += jump(held & step.value != 0),
                ANSWER => return step.value,
                other => panic!("no operation is {other}"),
            }
        }
    }

    fn refused(error: libc::c_int) -> u32 {
        SECCOMP_RET_ERRNO | error.cast_unsigned()
    }

    #[test]
    fn each_listed_call_is_refused_and_the_others_are_not() {
        for call in 0..1000 {
            let want = if UNKNOWN.iter().any(|known| number(*known) == call) {
                refused(libc::ENOSYS)
            } else if FORBIDDEN.iter().any(|known| number(*known) == call) {
                refused(libc::EPERM)
            } else {
                SECCOMP_RET_ALLOW
            };
            assert_eq!(judged(NATIVE, call, 1), want, "{call}");
        }
    }

    #[test]
    fn a_second_way_to_make_a_call_does_not_exist() {
        let read = number(libc::SYS_read);
        assert_eq!(judged(NATIVE, read, 0), SECCOMP_RET_ALLOW);
        assert_eq!(judged(NATIVE, read | X32, 0), refused(libc::ENOSYS));
        assert_eq!(judged(0x4000_0003, read, 0), refused(libc::ENOSYS));
    }

    #[test]
    fn a_clone_starts_a_thread_and_no_namespace() {
        let clone = number(libc::SYS_clone);
        assert_eq!(judged(NATIVE, clone, 0x003d_0f00), SECCOMP_RET_ALLOW);
        for bit in [17, 25, 26, 27, 28, 29, 30] {
            assert_eq!(
                judged(NATIVE, clone, (1 << bit) + 17),
                refused(libc::EPERM),
                "{bit}"
            );
        }
    }

    #[test]
    fn a_socket_and_a_pair_of_them_have_a_usual_family() {
        let usual = FAMILIES.map(i32::cast_unsigned);
        for call in [libc::SYS_socket, libc::SYS_socketpair] {
            for family in 0..64 {
                let want = if usual.contains(&family) {
                    SECCOMP_RET_ALLOW
                } else {
                    refused(libc::EAFNOSUPPORT)
                };
                assert_eq!(
                    judged(NATIVE, number(call), family.into()),
                    want,
                    "{family}"
                );
            }
        }
    }
}
