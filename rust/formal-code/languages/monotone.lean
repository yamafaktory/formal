open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.Forever_monotone {β γ : Type} [PartialOrder γ]
    (k : Lang.Forever) (b : β) (f : γ → Unit → β → Option (ForInStep β)) (hf : monotone f) :
    monotone fun c => forIn k b (f c) := by
  refine monotone_of fun x y r hxy held => ?_
  refine Lang.loopFrom.partial_correctness (f x ())
    (fun b r => Lang.loopFrom (f y ()) b = some r) (fun g ih b r held => ?_) b r held
  rw [Lang.loopFrom]
  cases step : f x () b with
  | none => simp [step] at held
  | some s =>
    have same := agrees (f := fun c => f c () b) (fun x y h => hf x y h () b) hxy step
    cases s with
    | done c => simpa [step, same] using held
    | yield c => simpa [same] using ih c r (by simpa [step] using held)

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.firstHeldOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option (Option β)) (h : monotone f) :
    monotone fun c => Lang.firstHeldOrStop xs (f c) := by
  induction xs with
  | nil => exact monotone_const _
  | cons x xs ih =>
    unfold Lang.firstHeldOrStop
    formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.dropStartsWhereOrStop_monotone {γ : Type} [PartialOrder γ]
    (xs : List Char) (f : γ → Char → Option Bool) (h : monotone f) :
    monotone fun c => Lang.dropStartsWhereOrStop xs (f c) := by
  induction xs with
  | nil => exact monotone_const _
  | cons x xs ih =>
    unfold Lang.dropStartsWhereOrStop
    formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.mappedOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.mappedOrStop x (f c) := by
  unfold Lang.mappedOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.chainedOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → α → Option (Option β)) (hf : monotone f) :
    monotone fun c => Lang.chainedOrStop x (f c) := by
  unfold Lang.chainedOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.passedOrStop_monotone {α γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.passedOrStop x (f c) := by
  unfold Lang.passedOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.anyHeldOrStop_monotone {α γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.anyHeldOrStop x (f c) := by
  unfold Lang.anyHeldOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.eachHeldOrStop_monotone {α γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.eachHeldOrStop x (f c) := by
  unfold Lang.eachHeldOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.mappedOrOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (x : Option α) (y : β) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.mappedOrOrStop x y (f c) := by
  unfold Lang.mappedOrOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.mappedElseOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (x : Option α) (g : γ → Unit → Option β) (f : γ → α → Option β) (hg : monotone g)
    (hf : monotone f) :
    monotone fun c => Lang.mappedElseOrStop x (g c) (f c) := by
  unfold Lang.mappedElseOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.heldElseOrStop_monotone {α γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → Unit → Option α) (hf : monotone f) :
    monotone fun c => Lang.heldElseOrStop x (f c) := by
  unfold Lang.heldElseOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.orElseOrStop_monotone {α γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → Unit → Option (Option α)) (hf : monotone f) :
    monotone fun c => Lang.orElseOrStop x (f c) := by
  unfold Lang.orElseOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.eachOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.eachOrStop xs (f c) := by
  unfold Lang.eachOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.thoseOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.thoseOrStop xs (f c) := by
  unfold Lang.thoseOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.eachHeldOfOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option (Option β)) (hf : monotone f) :
    monotone fun c => Lang.eachHeldOfOrStop xs (f c) := by
  unfold Lang.eachHeldOfOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.eachOfOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option (List β)) (hf : monotone f) :
    monotone fun c => Lang.eachOfOrStop xs (f c) := by
  unfold Lang.eachOfOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.firstOfOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.firstOfOrStop xs (f c) := by
  unfold Lang.firstOfOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.placeWhereOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.placeWhereOrStop xs (f c) := by
  unfold Lang.placeWhereOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.anyOfOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.anyOfOrStop xs (f c) := by
  unfold Lang.anyOfOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.allOfOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.allOfOrStop xs (f c) := by
  unfold Lang.allOfOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.foldOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (y : β) (f : γ → β → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.foldOrStop xs y (f c) := by
  unfold Lang.foldOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.thenRunOrStop_monotone {α γ : Type} [PartialOrder γ]
    (b : Bool) (f : γ → Unit → Option α) (hf : monotone f) :
    monotone fun c => Lang.thenRunOrStop b (f c) := by
  unfold Lang.thenRunOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.dropEndsWhereOrStop_monotone {γ : Type} [PartialOrder γ]
    (s : List Char) (f : γ → Char → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.dropEndsWhereOrStop s (f c) := by
  unfold Lang.dropEndsWhereOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.dropAroundWhereOrStop_monotone {γ : Type} [PartialOrder γ]
    (s : List Char) (f : γ → Char → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.dropAroundWhereOrStop s (f c) := by
  unfold Lang.dropAroundWhereOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.placeOfCharOrStop_monotone {γ : Type} [PartialOrder γ]
    (text : List Char) (f : γ → Char → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.placeOfCharOrStop text (f c) := by
  unfold Lang.placeOfCharOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.startsWhereOrStop_monotone {γ : Type} [PartialOrder γ]
    (text : List Char) (f : γ → Char → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.startsWhereOrStop text (f c) := by
  unfold Lang.startsWhereOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.orBadElseOrStop_monotone {α ε γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → Unit → Option ε) (hf : monotone f) :
    monotone fun c => Lang.orBadElseOrStop x (f c) := by
  unfold Lang.orBadElseOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.mappedGoodOrStop_monotone {α β ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.mappedGoodOrStop r (f c) := by
  unfold Lang.mappedGoodOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.mappedBadOrStop_monotone {α δ ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (f : γ → ε → Option δ) (hf : monotone f) :
    monotone fun c => Lang.mappedBadOrStop r (f c) := by
  unfold Lang.mappedBadOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.chainedGoodOrStop_monotone {α β ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (f : γ → α → Option (Result β ε)) (hf : monotone f) :
    monotone fun c => Lang.chainedGoodOrStop r (f c) := by
  unfold Lang.chainedGoodOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.chainedBadOrStop_monotone {α δ ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (f : γ → ε → Option (Result α δ)) (hf : monotone f) :
    monotone fun c => Lang.chainedBadOrStop r (f c) := by
  unfold Lang.chainedBadOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.goodMappedElseOrStop_monotone {α β ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (g : γ → ε → Option β) (f : γ → α → Option β) (hg : monotone g)
    (hf : monotone f) :
    monotone fun c => Lang.goodMappedElseOrStop r (g c) (f c) := by
  unfold Lang.goodMappedElseOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.goodElseOrStop_monotone {α ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (f : γ → ε → Option α) (hf : monotone f) :
    monotone fun c => Lang.goodElseOrStop r (f c) := by
  unfold Lang.goodElseOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.goodMappedOrOrStop_monotone {α β ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (y : β) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.goodMappedOrOrStop r y (f c) := by
  unfold Lang.goodMappedOrOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.anyGoodOrStop_monotone {α ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.anyGoodOrStop r (f c) := by
  unfold Lang.anyGoodOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.anyBadOrStop_monotone {α ε γ : Type} [PartialOrder γ]
    (r : Result α ε) (f : γ → ε → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.anyBadOrStop r (f c) := by
  unfold Lang.anyBadOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.highestByOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Int) (hf : monotone f) :
    monotone fun c => Lang.highestByOrStop xs (f c) := by
  unfold Lang.highestByOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.lowestByOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Int) (hf : monotone f) :
    monotone fun c => Lang.lowestByOrStop xs (f c) := by
  unfold Lang.lowestByOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.sortedByOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Int) (hf : monotone f) :
    monotone fun c => Lang.sortedByOrStop xs (f c) := by
  unfold Lang.sortedByOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.sortedUpByOrStop_monotone {α κ γ : Type} [Ord κ] [PartialOrder γ]
    (xs : List α) (f : γ → α → Option κ) (hf : monotone f) :
    monotone fun c => Lang.sortedUpByOrStop xs (f c) := by
  unfold Lang.sortedUpByOrStop
  formal_monotone
