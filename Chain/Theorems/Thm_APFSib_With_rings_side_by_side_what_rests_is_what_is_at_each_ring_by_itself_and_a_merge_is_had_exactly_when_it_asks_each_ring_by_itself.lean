/-
name: APFSib_With_rings_side_by_side_what_rests_is_what_is_at_each_ring_by_itself_and_a_merge_is_had_exactly_when_it_asks_each_ring_by_itself
title: With rings side by side what rests is what is at each ring by itself and a merge is had exactly when it asks each ring by itself
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Any number of rings, each with a line of its own and nothing that takes one to another. Every ring can be set as one likes and the common knock is a hold, and no hold takes one ring to another. So the count of record 193 does not follow from a drawing alone.
 Proved here: each_ring_keeps_to_itself, set_as_one_likes, the_common_knock_is_there, what_rests_side_by_side, had_exactly_when_ring_by_ring.
note: Sib 698, passed by Auditor 331 as a conditional characterization, to be kept beside the ruled ends and not put in their place. The closing tests and the preparations are supplied. The common knock is asked, and something weaker would do: that some whole number of times it is a merge of the context's own holds. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_In_any_context_whose_own_steps_can_do_the_common_knock_the_score_is_a_bill_of_a_closed_run_and_families_are_told_alike_exactly_when_they_come_to_one_vector
import Theorems.Thm_APFSib_Some_whole_number_of_times_over_a_merge_of_runs_is_a_merge_of_the_contexts_own_holds_exactly_when_it_goes_with_everything_that_rests_in_the_context
import Theorems.Thm_APFSib_Every_context_whose_own_steps_can_do_the_common_knock_has_its_ends_whatever_it_is_made_of_and_however_few_its_holds
import Definitions.Def_APFSib_WhatIsAskedOfTheHoldsOfAContextAndWhatItIsForAThingToRestInIt
import Definitions.Def_APFSib_ThingsInWholeNumbersThatCanBeAddedAndTurnedAQuarterAndWhatItIsToBeAtRightAngles
import Definitions.Def_APFSib_TheEndsThatAContextHasSaidOfItsOwnHoldsAndOfWhatRestsInIt

set_option autoImplicit false

namespace APFSib.AnyContext

open APFSib.EveryContext APFSib.TheMoverDrawn APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Experiments Matrix

open APFSib.K2OnTheOccupant (holdsOf a_run_does_what_its_matrix_does runNum)

variable {N : ℕ} (τ : Fin 0 → Equiv.Perm (Fin N))

/-- no hold there takes one ring to another -/
theorem each_ring_keeps_to_itself : ∀ w ∈ holdsIn (drawn τ), ∀ a b, a ≠ b → ract w a b = 0 := by
  have alone : ∀ (u : List (Name N 0)) (p p' : Fin N → Out) (r : Fin N), p r = p' r → runs τ u p r = runs τ u p' r := fun u => by
    induction u with
    | nil => exact fun p p' r e => e
    | cons ℓ u ih =>
      intro p p' r e
      refine ih _ _ r ?_
      cases ℓ with
      | inl r₀ =>
        show Function.update p r₀ _ r = Function.update p' r₀ _ r
        by_cases h : r = r₀
        · subst h; simp [e]
        · simp [h, e]
      | inr j => exact j.elim0
  intro w ⟨u, _, hu⟩ a b ab
  obtain ⟨σ, e, h⟩ := APFSib.FewerMoves.run_form w
  by_cases hs : b = σ a
  · exfalso
    have go : ∀ p : Fin N → Out, asOuts (runs τ u p) = doneTo (holdsOf w) (asOuts p) := fun p => by
      let x : (drawn τ).X := ⟨rest τ p, a_rest_is_settled τ p⟩
      have r : (drawn τ).reads x = asOuts p := reads_rest τ p
      have l : TheMoverDrawn.reads (TheMoverDrawn.run τ u x.1) = asOuts (runs τ u p) := reads_run τ u (a_rest_is_settled τ p)
      have := hu x
      rw [r] at this
      exact l.symm.trans ((drawn_reads τ u x).symm.trans this)
    let p : Fin N → Out := fun _ => (false, false)
    let p' : Fin N → Out := Function.update p b (true, true)
    have same := alone u p p' a (by simp [p', ab])
    have ph : ∀ q, phases (asOuts (runs τ u q)) a = Complex.I ^ e a * phases (asOuts q) b := fun q => by
      rw [go, a_run_does_what_its_matrix_does, h, ← mulVec_mulVec, mulVec_diagonal, hs]
      congr 1; simp [P, mulVec, dotProduct]
    have x := ph p; have y := ph p'
    have eq : phases (asOuts (runs τ u p)) a = phases (asOuts (runs τ u p')) a := by simp [phases, asOuts, same]
    rw [x, y] at eq
    have := mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) eq
    simp [phases, asOuts, p, p', APFSib.MobiusOccupant.ContextHoldReach.ph] at this
    norm_num [Complex.ext_iff] at this
  · rw [h]; simp [Matrix.diagonal_mul, P, hs]

/-- each ring can be set as one likes, by a hold -/
theorem set_as_one_likes (o : Outs N) : ∃ w ∈ holdsIn (drawn τ), ract w = diagonal (-phases o) := by
  obtain ⟨w, hw, e⟩ := own_knocks_reach_every_reading τ o
  refine ⟨w, hw, ?_⟩
  have k : -phases o = ract w *ᵥ fun _ => 1 := by rw [← e]; exact (taken_is w).symm
  ext a b
  by_cases c : a = b
  · subst c
    rw [diagonal_apply_eq, k, mulVec, dotProduct, Finset.sum_eq_single a (fun x _ hx => by rw [each_ring_keeps_to_itself τ w hw a x (Ne.symm hx), zero_mul]) (by simp), mul_one]
  · rw [diagonal_apply_ne _ c, each_ring_keeps_to_itself τ w hw a b c]

/-- the common knock is a hold there -/
theorem the_common_knock_is_there : ∃ w ∈ holdsIn (drawn τ), ract w = Complex.I • 1 := by
  obtain ⟨w, hw, e⟩ := set_as_one_likes τ fun i => i.2
  refine ⟨w, hw, ?_⟩
  rw [e, smul_one_eq_diagonal]; congr 1; funext r; simp [phases, ph]

/-- **What rests there** is what is at each ring by itself, and nothing else -/
theorem what_rests_side_by_side (K : Matrix (Fin N) (Fin N) ℂ) : Rests (holdsIn (drawn τ)) K ↔ ∀ a b, a ≠ b → K a b = 0 := by
  constructor
  · intro h a b ab
    obtain ⟨w, hw, e⟩ := set_as_one_likes τ fun i => decide (i.1 = a)
    have := congrFun (congrFun (h w hw) a) b
    rw [e, diagonal_mul, mul_diagonal] at this
    simp [phases, ph, Ne.symm ab] at this
    have two : (2 : ℂ) * K a b = 0 := by linear_combination this
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  · intro d w hw
    have o := each_ring_keeps_to_itself τ w hw
    have dw : ract w = diagonal fun a => ract w a a := by
      ext a b; by_cases c : a = b
      · subst c; simp
      · rw [diagonal_apply_ne _ c, o a b c]
    have dk : K = diagonal fun a => K a a := by
      ext a b; by_cases c : a = b
      · subst c; simp
      · rw [diagonal_apply_ne _ c, d a b c]
    rw [dw, dk, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext a; ring

/-- **So a merge is had there exactly when it asks each ring by itself** -/
theorem had_exactly_when_ring_by_ring (S : List (List (RMove N))) :
    (∃ k : ℕ, 1 ≤ k ∧ ∃ S', There (holdsIn (drawn τ)) S' ∧ runNum S' = (k : ℂ) • runNum S) ↔ ∀ a b, a ≠ b → runNum S a b = 0 := by
  have h := every_context_has_them (drawn τ) (the_common_knock_is_there τ)
  rw [had_exactly_when_it_goes_with_all_that_rests h]
  constructor
  · intro g a b ab
    have := congrFun (congrFun (g (Matrix.single a a 1) ((what_rests_side_by_side τ _).2 fun x y xy => by
      rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact xy rfl)) a) b
    simpa [Matrix.mul_apply, Matrix.single_apply, ab] using this.symm
  · intro d K hK
    have k := (what_rests_side_by_side τ K).1 hK
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a (fun x _ hx => by rw [d a x (Ne.symm hx), zero_mul]) (by simp)]
    by_cases ab : a = b
    · subst ab; rw [Finset.sum_eq_single a (fun x _ hx => by rw [k a x (Ne.symm hx), zero_mul]) (by simp), mul_comm]
    · rw [k a b ab, mul_zero, Finset.sum_eq_zero fun x _ => ?_]
      by_cases ax : a = x
      · subst ax; rw [d a b ab, mul_zero]
      · rw [k a x ax, zero_mul]

end APFSib.AnyContext
