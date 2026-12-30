//! Each machine of a function that starts tasks ends in each way that the function can, and in no other.

use std::{
    fmt::Write as _,
    fs,
    panic::catch_unwind,
    path::PathBuf,
    process::Command,
    sync::atomic::{
        AtomicUsize,
        Ordering,
    },
    thread,
};

use formal_lean::paths::Paths;

#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/tasks/async.rs"]
mod asynchronous;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/tasks/threads.rs"]
mod code;

const WORKERS: usize = 4;
const RUNS: usize = 300;

struct Case {
    file: String,
    function: String,
    answers: Vec<i64>,
    panics: bool,
    deadlocks: bool,
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/tasks")
}

fn cases() -> Vec<Case> {
    let text = fs::read_to_string(root().join("cases.toml")).expect("the cases");
    let table: toml::Table = text.parse().expect("a list of cases");
    let word = |case: &toml::Value, name: &str| case[name].as_str().expect("text").to_string();
    let flag = |case: &toml::Value, name: &str| case[name].as_bool().expect("a truth value");
    let all = table["case"].as_array().expect("a list");
    all.iter()
        .map(|case| Case {
            file: word(case, "file"),
            function: word(case, "function"),
            answers: case["answers"]
                .as_array()
                .expect("a list")
                .iter()
                .map(|answer| answer.as_integer().expect("a number"))
                .collect(),
            panics: flag(case, "panics"),
            deadlocks: flag(case, "deadlocks"),
        })
        .collect()
}

fn formal(words: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .args(words)
        .output()
        .expect("formal runs");
    let (said, wrong) = (output.stdout, output.stderr);
    String::from_utf8_lossy(&said).into_owned() + &String::from_utf8_lossy(&wrong)
}

fn difference(case: &Case) -> Option<String> {
    let name = format!("{} {}", case.file, case.function);
    let dir = tempfile::tempdir().expect("a folder");
    let model = formal(&[
        "model",
        &root().join(&case.file).display().to_string(),
        &case.function,
    ]);
    let Some((spec, end)) = model.rsplit_once("\nend ") else {
        return Some(format!("{name} has no machine\n{model}"));
    };
    let mut spec = format!(
        "{spec}\ndef within (s : State) : Prop := s.tasks.all (·.answer.all ({:?}.contains ·))\n",
        case.answers
    );
    let mut wanted = vec![("within".to_string(), true)];
    for answer in &case.answers {
        let _ = write!(
            spec,
            "\ndef not_{answer} (s : State) : Prop := s.tasks.all (·.answer.all (· != {answer}))\n"
        );
        wanted.push((format!("not_{answer}"), false));
    }
    wanted.push(("no_task_panics".to_string(), !case.panics));
    wanted.push(("no_deadlock".to_string(), !case.deadlocks));
    let file = dir.path().join("Tasks.lean");
    fs::write(&file, format!("{spec}\nend {end}")).expect("writable");
    let said = formal(&["check", &file.display().to_string()]);
    let is_told = |(property, holds): &(String, bool)| {
        let sign = if *holds { '✓' } else { '✗' };
        said.lines().any(|line| {
            line.starts_with(sign)
                && line.contains(&format!(".{property}.always "))
                && (*holds || line.contains("refuted"))
        })
    };
    let wrong = wanted.iter().find(|wanted| !is_told(wanted));
    wrong.map(|(property, _)| format!("{name}: {property}\n{said}"))
}

#[test]
fn each_machine_ends_in_each_way_that_its_function_can() {
    let project = Paths::from_env().lean_project_dir;
    if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
        return;
    }
    let cases = cases();
    let next = AtomicUsize::new(0);
    let wrong: Vec<String> = thread::scope(|scope| {
        let worker = || {
            let case = || cases.get(next.fetch_add(1, Ordering::Relaxed));
            std::iter::from_fn(case)
                .filter_map(difference)
                .collect::<Vec<_>>()
        };
        let workers: Vec<_> = (0..WORKERS).map(|_| scope.spawn(worker)).collect();
        let joined = workers.into_iter();
        joined
            .flat_map(|worker| worker.join().expect("no worker panics"))
            .collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn each_run_of_a_function_ends_in_one_of_its_recorded_ways() {
    std::panic::set_hook(Box::new(|info| {
        if !info
            .location()
            .is_some_and(|place| place.file().contains("fixtures/tasks"))
        {
            eprintln!("{info}");
        }
    }));
    for case in cases() {
        if case.deadlocks {
            continue;
        }
        let name = match case.file.as_str() {
            "threads.rs" => case.function.clone(),
            file => format!("{file} {}", case.function),
        };
        for _ in 0..RUNS {
            match catch_unwind(|| run(&name)) {
                Ok(answer) => assert!(case.answers.contains(&answer), "{} {answer}", case.function),
                Err(_) => assert!(case.panics, "{} panics", case.function),
            }
        }
    }
}

fn waited<T>(answer: impl Future<Output = T>) -> T {
    let mut runtime = tokio::runtime::Builder::new_multi_thread();
    let runtime = runtime.worker_threads(4).build().expect("a runtime");
    runtime.block_on(answer)
}

fn run(function: &str) -> i64 {
    match function {
        "lost_update" => code::lost_update().into(),
        "one_step_each" => code::one_step_each().into(),
        "one_relaxed_counter" => {
            i64::try_from(code::one_relaxed_counter()).expect("a small answer")
        }
        "a_load_and_a_store" => code::a_load_and_a_store().into(),
        "two_senders" => code::two_senders().into(),
        "a_value_from_each" => code::a_value_from_each(2).into(),
        "a_test_before_the_lock" => code::a_test_before_the_lock().into(),
        "a_guard_in_a_loop" => code::a_guard_in_a_loop().into(),
        "compare_and_exchange" => code::compare_and_exchange().into(),
        "a_flag_before_its_data" => code::a_flag_before_its_data().into(),
        "a_value_from_a_scope" => code::a_value_from_a_scope().into(),
        "a_receiver_that_is_gone" => code::a_receiver_that_is_gone().into(),
        "joined_at_once" => code::joined_at_once().into(),
        "a_loop_that_leaves_a_receiver" => code::a_loop_that_leaves_a_receiver().into(),
        "a_receiver_that_a_loop_uses_up" => code::a_receiver_that_a_loop_uses_up().into(),
        "a_free_thread_in_a_scope" => code::a_free_thread_in_a_scope().into(),
        "a_lock_with_a_told_type" => code::a_lock_with_a_told_type().into(),
        "a_channel_with_a_told_type" => code::a_channel_with_a_told_type().into(),
        "a_shift_by_another_type" => code::a_shift_by_another_type().into(),
        "a_lock_on_three_lines" => code::a_lock_on_three_lines().into(),
        "a_lock_with_a_named_message" => code::a_lock_with_a_named_message().into(),
        "a_lock_made_from_a_lock" => code::a_lock_made_from_a_lock().into(),
        "a_lock_made_from_a_message" => code::a_lock_made_from_a_message().into(),
        "a_lock_made_from_a_join" => code::a_lock_made_from_a_join().into(),
        "a_panic_before_a_wait" => code::a_panic_before_a_wait(2).into(),
        "a_name_in_the_end_of_a_range" => code::a_name_in_the_end_of_a_range(2).into(),
        "a_channel_made_again" => code::a_channel_made_again().into(),
        "an_exchange_that_the_code_unwraps" => code::an_exchange_that_the_code_unwraps().into(),
        "a_message_without_a_value" => code::a_message_without_a_value().into(),
        "a_join_without_a_value" => code::a_join_without_a_value().into(),
        "an_atomic_with_a_computed_argument" => code::an_atomic_with_a_computed_argument(2).into(),
        "an_exchange_whose_new_value_panics" => code::an_exchange_whose_new_value_panics(2).into(),
        "a_loop_that_counts_below_zero" => code::a_loop_that_counts_below_zero().into(),
        "a_map_that_counts_too_far" => code::a_map_that_counts_too_far().into(),
        "a_scope_in_a_scope" => code::a_scope_in_a_scope().into(),
        "a_task_that_drops_in_the_order_of_use" => {
            code::a_task_that_drops_in_the_order_of_use().into()
        }
        "async.rs three_senders" => waited(asynchronous::three_senders()).into(),
        "async.rs lost_update" => waited(asynchronous::lost_update()).into(),
        _ => panic!("no such function"),
    }
}
