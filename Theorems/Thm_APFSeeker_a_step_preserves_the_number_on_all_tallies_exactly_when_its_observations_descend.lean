/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_a_step_preserves_the_number_on_all_tallies_exactly_when_its_observations_descend
title: When additive steps descend and why a later oriented observation can fail to descend
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: When additive steps descend and why a later oriented observation can fail to descend. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_opposite_pairs_of_held_contexts_separate_under_one_reversible_permutation

set_option autoImplicit false

namespace Seeker.Fiber220

open APFOccupant.AnyRings APFOriented APFSib.GaussianFromOM
open APFBuilder.CallSevenFromSteps

variable {n : ℕ}

/-- For an additive action this is a test at the zero sector alone. No
assumption of preservation of K1's score, or of absolute size, is needed. -/
theorem neutralIff (f : (WayN n → ℤ) → (WayN n → ℤ))
    (add : ∀ t u, f (t + u) = f t + f u) :
    (∀ t u, numN t = numN u → numN (f t) = numN (f u)) ↔
    (∀ t, (∀ w, t w = t (oppN w)) → ∀ w, f t w = f t (oppN w)) := by
  have delta (t u : WayN n → ℤ) :
      numN t = numN u ↔ ∀ w, (t - u) w = (t - u) (oppN w) := by
    rw [two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity]
    constructor
    · intro e w
      have h := congrFun e w
      simp only [omult, Pi.sub_apply] at h ⊢
      omega
    · intro e
      funext w
      have h := e w
      simp only [omult, Pi.sub_apply] at h ⊢
      omega
  have sub (t u : WayN n → ℤ) : f (t - u) = f t - f u := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add, sub_add_cancel]
  constructor
  · intro step t ht
    have z : f 0 = 0 := by
      have h := add 0 0
      rw [zero_add] at h
      exact add_left_cancel ((add_zero (f 0)).trans h).symm
    have h := (delta _ _).mp (step t 0 ((delta _ _).mpr (by simpa using ht)))
    simpa only [z, sub_zero] using h
  · intro symm t u h
    rw [delta, ← sub]
    exact symm _ ((delta _ _).mp h)

/-- Applying the actual Builder end with an algebraic supplier of the step law. -/
theorem familyEnd {S κ : Type*} (act : S → (WayN n → ℤ) → (WayN n → ℤ))
    (add : ∀ s t u, act s (t + u) = act s t + act s u)
    (half : ∀ s t w, act s (fun v => t (oppN v)) w = act s t (oppN w))
    (ρ : κ → (WayN n → ℤ) → Bool) (hOM : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (F F' : FamilyN n) :
    (tallyN F = tallyN F' →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN F')) = true) ∧
      (omult oppN (tallyN F) = omult oppN (tallyN F') →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN F')) = true) := by
  apply where_every_step_acts_through_the_number_the_family_ends_hold_with_no_call_7 act _ ρ hOM
  intro s
  apply (neutralIff _ (add s)).mpr
  intro t ht w
  rw [← half, show (fun v => t (oppN v)) = t from (funext ht).symm]

/-- For any step including nonlinear ones, the exact issue is closure
of oriented observations under precomposition. The separating functions
used in the reverse implication need not be installed physical tests. -/
theorem pullbackIff (f : (WayN n → ℤ) → (WayN n → ℤ)) :
    (∀ t u, numN t = numN u → numN (f t) = numN (f u)) ↔
      ∀ r : (WayN n → ℤ) → Bool, ReadsOnlyOrientedMultiplicity oppN r →
        ReadsOnlyOrientedMultiplicity oppN (fun t => r (f t)) := by
  constructor
  · intro e r hr t u h
    apply hr
    rw [← two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity]
    exact e _ _ ((two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity _ _).mpr h)
  · intro pull t u e
    classical
    have h := pull (fun z => decide (numN (f t) = numN z))
      (fun a b h => by
        exact congrArg (fun z => decide (numN (f t) = z))
          ((two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity a b).mpr h))
      t u ((two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity _ _).mp e)
    exact of_decide_eq_true (h.symm.trans (decide_eq_true rfl))

/-- A specific observation of the output that does not descend on the input. -/
theorem lost (r : (WayN 2 → ℤ) → Bool)
    (p : ∀ t, r t = decide (0 < omult oppN t (0,false,true))) :
    ReadsOnlyOrientedMultiplicity oppN r ∧
    (∀ a, r (action (tallyN (pair a))) = a) ∧
    ¬ ReadsOnlyOrientedMultiplicity oppN (fun t => r (action t)) := by
  have answer (a : Bool) : r (action (tallyN (pair a))) = a := by
    rw [p]
    change decide (0 < action _ (0,false,true) - action _ (0,true,false)) = a
    rw [after, after]
    cases a <;> decide
  refine ⟨fun t u h => by rw [p, p, h], answer, ?_⟩
  intro h
  have e := h _ _
    ((two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity _ _).mp oneNumber)
  exact (by decide : true ≠ false) ((answer true).symm.trans (e.trans (answer false)))

end Seeker.Fiber220
