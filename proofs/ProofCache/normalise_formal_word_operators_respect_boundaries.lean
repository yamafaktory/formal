import Mathlib

namespace ProofCache

theorem normalise_formal_word_operators_respect_boundaries.holds :
    normalise_formal_word_operators_respect_boundaries := by
  unfold normalise_formal_word_operators_respect_boundaries
  decide +kernel

end ProofCache
