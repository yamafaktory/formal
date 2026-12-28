use std::fmt;

#[derive(Debug, Clone, PartialEq)]
pub enum Fault {
    Missing(String),
    TooLong { size: usize },
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fault")
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Task {
    pub name: String,
    pub rank: i64,
    pub after: Option<u8>,
}

pub fn left_over(items: &[i64], low: i64) -> (Vec<i64>, usize) {
    let mut kept = items.to_vec();
    kept.retain(|item| *item > low);
    let count = kept.len();
    kept.push(low);
    (kept, count)
}

pub fn ranked(tasks: &[Task]) -> Vec<Task> {
    let mut sorted = tasks.to_vec();
    sorted.sort_by_key(|task| task.rank);
    sorted
}

pub fn sides(items: &[i64], n: i64) -> (Vec<i64>, Vec<i64>, Vec<(usize, bool)>) {
    let (low, high): (Vec<i64>, Vec<i64>) = items.iter().partition(|item| **item < n);
    let (places, large): (Vec<usize>, Vec<bool>) = items
        .iter()
        .enumerate()
        .map(|(at, item)| (at, *item > 3))
        .unzip();
    (low, high, places.into_iter().zip(large).collect())
}

pub fn every_nth(items: &[i64], n: u8) -> Vec<i64> {
    items.iter().step_by(n as usize).copied().collect()
}

pub fn first_seen(task: &Task, n: u8) -> (u8, Option<u8>, usize) {
    let mut held = task.after;
    let first = *held.get_or_insert(n);
    let length = task
        .after
        .map_or_default(|after| after as usize + task.name.len());
    (first, held, length)
}

pub fn checked_name(task: &Task, most: usize) -> Result<String, Fault> {
    if task.name.is_empty() {
        return Err(Fault::Missing(task.rank.to_string()));
    }
    let size = task.name.len();
    if size > most {
        return Err(Fault::TooLong { size });
    }
    Ok(task.name.clone())
}
