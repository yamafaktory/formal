//! The time of a run, as a person reads it.

use formal_service::checker::fmt_elapsed;

use super::*;

#[test]
fn under_a_minute_is_tenths_of_a_second() {
    assert_eq!(fmt_elapsed(Duration::from_millis(3140)), "3.1s");
}

#[test]
fn over_a_minute_is_minutes_and_seconds() {
    assert_eq!(fmt_elapsed(Duration::from_secs(125)), "2m 5s");
    assert_eq!(fmt_elapsed(Duration::from_mins(1)), "1m 0s");
}
