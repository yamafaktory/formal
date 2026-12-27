//! The tactics formal tries when a proof fails.

use std::time::{
    Duration,
    Instant,
};

use formal_lean::{
    logger::{
        Tag,
        log,
    },
    verifier::{
        LeanResult,
        as_premise_search,
        replace_proof,
        suggested_tactic,
    },
};

use super::{
    Checker,
    outcome::fmt_elapsed,
    verifier::Verifier,
};

/// What the tactic chain gets before it is abandoned.
pub const AUTO_TACTIC_TIMEOUT: Duration = Duration::from_secs(20);

/// What premise search gets.
///
/// `exact?` searches all of Mathlib. A hit costs about 8s; this caps what a miss
/// can waste, since a miss is pure overhead on top of the retry that follows.
const PREMISE_SEARCH_TIMEOUT: Duration = Duration::from_secs(30);

impl<V: Verifier> Checker<'_, V> {
    /// Try the tactic chain, then Mathlib premise search, before paying for a retry.
    ///
    /// Nothing when neither closes the goal, in which case the caller's own verdict
    /// stands.
    #[must_use]
    pub fn recover(
        &self,
        entry_id: &str,
        proof_code: &str,
        started_at: Instant,
    ) -> Option<(String, LeanResult)> {
        if let Some(auto_code) = self.verifier.auto_tactic_attempt(proof_code) {
            log(
                Tag::Verify,
                &format!("{entry_id} trying auto-tactics before a retry..."),
            );
            let auto_result = self.checked(&auto_code, Some(AUTO_TACTIC_TIMEOUT));
            if auto_result.success {
                log(
                    Tag::Ok,
                    &format!(
                        "{entry_id} ✓ auto-proved ({})",
                        fmt_elapsed(started_at.elapsed())
                    ),
                );
                return Some((auto_code, auto_result));
            }
        }

        let search_code = as_premise_search(proof_code)?;
        log(
            Tag::Verify,
            &format!("{entry_id} searching Mathlib for a closing lemma..."),
        );
        let search_result = self.checked(&search_code, Some(PREMISE_SEARCH_TIMEOUT));
        let tactic = suggested_tactic(&search_result.output)?;

        // Store the concrete term rather than the search tactic: exact? is slow to
        // re-check and its answer can move with Mathlib.
        log(Tag::Lean, &format!("{entry_id} Mathlib suggests: {tactic}"));
        let final_code = replace_proof(proof_code, &tactic)?;
        let final_result = self.checked(&final_code, None);
        if final_result.success {
            log(
                Tag::Ok,
                &format!(
                    "{entry_id} ✓ proved by premise search ({})",
                    fmt_elapsed(started_at.elapsed())
                ),
            );
            return Some((final_code, final_result));
        }
        search_result
            .success
            .then_some((search_code, search_result))
    }
}
