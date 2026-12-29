/-! What lets a model follow a function that calls itself inside a function it hands on. -/

namespace Formal.Recursion

export Lean.Order (PartialOrder monotone monotone_const monotone_apply)

open Lean.Order in
macro "formal_monotone" : tactic => `(tactic|
  repeat' first
    | exact monotone_const _
    | assumption
    | (apply monotone_apply; assumption)
    | (apply monotone_apply; apply monotone_apply; assumption)
    | monotonicity)

open Lean.Order in
@[partial_fixpoint_monotone]
theorem option_map {α β γ : Type} [PartialOrder γ] (f : α → β) (x : γ → Option α)
    (h : monotone x) : monotone fun c => Option.map f (x c) := by
  have same : (fun c => Option.map f (x c)) = fun c => x c >>= fun a => some (f a) := by
    funext c
    cases x c <;> rfl
  rw [same]
  exact monotone_bind _ _ _ h (monotone_const _)

open Lean.Order in
theorem agrees {α γ : Type} [PartialOrder γ] {f : γ → Option α} (h : monotone f) {x y : γ}
    (hxy : PartialOrder.rel x y) {r : α} (held : f x = some r) : f y = some r := by
  have hs : FlatOrder.rel (f x) (f y) := h x y hxy
  rw [held] at hs
  generalize f y = z at hs
  cases hs
  rfl

open Lean.Order in
theorem monotone_of {α γ : Type} [PartialOrder γ] {f : γ → Option α}
    (h : ∀ x y r, PartialOrder.rel x y → f x = some r → f y = some r) : monotone f := by
  intro x y hxy
  show FlatOrder.rel (f x) (f y)
  cases held : f x with
  | none => exact .bot
  | some r =>
    rw [h x y r hxy held]
    exact .refl

end Formal.Recursion
