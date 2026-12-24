/-
name: APFSib_A_step_on_the_readings_that_changes_no_bill_of_two_readings_is_a_rearrangement_of_the_outputs_with_each_turned_over_or_not_and_has_a_way_back
title: A step on the readings that changes no bill of two readings is a rearrangement of the outputs with each turned over or not and has a way back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 keeps_the_score, told_by_the_score, a_step_that_changes_no_bill_is_a_rearrangement, a_rearrangement_changes_no_bill, it_has_a_way_back, it_goes_with_the_knock, and_back.
note: What two readings have alike is the number of outputs they read the same. Call 8 and record 193 stay in the count, and no saving is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoReadingsHaveAlikeAStepThatChangesNoBillAndAStepThatKeepsTheWayRound
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_it_is_one_piece_and_there_is_one_way_round_its_outputs_that_no_hold_changes
import Definitions.Def_APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece

set_option autoImplicit false

namespace APFSib.HoldFromTheBill

open APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock

variable {S : Type*} [Fintype S]

theorem score_is_alike_less_unlike (o o' : S → Bool) : score o o' = 2 * (alike o o' : ℝ) - Fintype.card S := by
  have h : ∀ p, sg (o p) * sg (o' p) = 2 * (if o p = o' p then (1 : ℝ) else 0) - 1 := fun p => by
    cases o p <;> cases o' p <;> norm_num [sg]
  unfold score alike
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

theorem keeps_the_score (f : (S → Bool) → S → Bool) (h : KeepsTheBill f) (o o' : S → Bool) : score (f o) (f o') = score o o' := by
  rw [score_is_alike_less_unlike, score_is_alike_less_unlike, h]

/-- Two readings that have the same alike with every reading are one. -/
theorem told_by_the_score (o o' : S → Bool) (h : ∀ x, score x o = score x o') : o = o' := by
  have h1 : alike o' o = Fintype.card S := by
    have h2 := h o'
    rw [score_is_alike_less_unlike, score_is_alike_less_unlike] at h2
    have h3 : alike o' o' = Fintype.card S := by simp [alike]
    rw [h3] at h2
    have h4 : (alike o' o : ℝ) = Fintype.card S := by linarith
    exact_mod_cast h4
  have h2 : (Finset.univ.filter fun p => o' p = o p) = Finset.univ := Finset.eq_univ_of_card _ h1
  funext p
  have := Finset.mem_univ p
  rw [← h2] at this
  exact (Finset.mem_filter.1 this).2.symm

/-- **1. A step that changes no bill is a rearrangement of the outputs, each turned over or not.** Nothing is said of outputs, of
moving them about, or of a way back. -/
theorem a_step_that_changes_no_bill_is_a_rearrangement (f : (S → Bool) → S → Bool) (h : KeepsTheBill f) :
    ∃ (π : Equiv.Perm S) (s : S → Bool), f = turn π s := by
  classical
  let z := f fun _ => false
  let w : S → S → Bool := fun p => f fun q => decide (q = p)
  -- `z` and `w p` differ at one output
  have one : ∀ p, ∃ q, (Finset.univ.filter fun r => ¬ z r = w p r) = {q} := fun p => by
    rw [← Finset.card_eq_one]
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S)) (fun r => z r = w p r)
    have h2 : (Finset.univ.filter fun r => z r = w p r).card = (Finset.univ.filter fun r : S => false = decide (r = p)).card :=
      h (fun _ => false) fun q => decide (q = p)
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S)) (fun r => false = decide (r = p))
    have h4 : (Finset.univ.filter fun r => ¬ false = decide (r = p)).card = 1 := by
      rw [Finset.card_eq_one]; exact ⟨p, by ext r; simp [eq_comm]⟩
    omega
  choose τ hτ using one
  have at_τ : ∀ p r, z r ≠ w p r ↔ r = τ p := fun p r => by
    have := Finset.ext_iff.1 (hτ p) r
    simpa using this
  -- so `f o` at `τ p` is `o p`, turned over where `z` is
  have key : ∀ o p, sg (o p) = sg (f o (τ p)) * sg (z (τ p)) := fun o p => by
    have h1 := keeps_the_score f h o fun _ => false
    have h2 := keeps_the_score f h o fun q => decide (q = p)
    have h3 : score o (fun _ => false) - score o (fun q => decide (q = p)) = 2 * sg (o p) := by
      unfold score
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · simp [sg]; split_ifs <;> norm_num
      · intro q _ hq; simp [hq]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have h4 : score (f o) z - score (f o) (w p) = 2 * (sg (f o (τ p)) * sg (z (τ p))) := by
      unfold score
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (τ p)]
      · have : z (τ p) ≠ w p (τ p) := (at_τ p _).2 rfl
        have h5 : w p (τ p) = !(z (τ p)) := by revert this; cases z (τ p) <;> cases w p (τ p) <;> decide
        rw [h5, sg_not]; ring
      · intro q _ hq
        have : z q = w p q := by by_contra h'; exact hq ((at_τ p q).1 h')
        rw [this, sub_self]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have h5 : score (f o) z = score o fun _ => false := h1
    have h6 : score (f o) (w p) = score o fun q => decide (q = p) := h2
    linarith
  have at_place : ∀ o p, f o (τ p) = xor (o p) (z (τ p)) := fun o p => by
    apply sg_inj
    rw [sg_xor, key o p, mul_assoc, sg_mul_self, mul_one]
  have inj : Function.Injective τ := fun p p' hp => by
    by_contra hne
    have h1 := at_place (fun q => decide (q = p)) p
    have h2 := at_place (fun q => decide (q = p)) p'
    rw [← hp, h1] at h2
    simp [Ne.symm hne] at h2
  let e : Equiv.Perm S := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 inj)
  refine ⟨e.symm, z, funext fun o => funext fun q => ?_⟩
  have h1 := at_place o (e.symm q)
  have h2 : τ (e.symm q) = q := e.apply_symm_apply q
  rw [h2] at h1
  exact h1

/-- And every rearrangement changes no bill. -/
theorem a_rearrangement_changes_no_bill (π : Equiv.Perm S) (s : S → Bool) : KeepsTheBill (turn π s) := fun o o' => by
  classical
  unfold alike turn
  refine Finset.card_bij (fun p _ => π p) (fun p hp => ?_) (fun p _ q _ h => π.injective h) (fun q hq => ⟨π.symm q, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    revert hp; cases o (π p) <;> cases o' (π p) <;> cases s p <;> decide
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hq ⊢
    rw [hq]

/-- **2. A step that keeps no bill changed has a way back that changes none.** -/
theorem it_has_a_way_back (f : (S → Bool) → S → Bool) (h : KeepsTheBill f) :
    ∃ g, KeepsTheBill g ∧ (∀ o, g (f o) = o) ∧ ∀ o, f (g o) = o := by
  obtain ⟨π, s, rfl⟩ := a_step_that_changes_no_bill_is_a_rearrangement f h
  refine ⟨turn π.symm fun p => s (π.symm p), a_rearrangement_changes_no_bill _ _, fun o => ?_, fun o => ?_⟩ <;>
    funext p <;> simp [turn]

/-- **3. A step that changes neither bill goes with the knock.** -/
theorem it_goes_with_the_knock (k f : (S → Bool) → S → Bool) (h : KeepsTheBill f) (hk : KeepsTheWayRound k f) (o : S → Bool) :
    f (k o) = k (f o) := by
  obtain ⟨g, -, -, hg⟩ := it_has_a_way_back f h
  refine told_by_the_score _ _ fun x => ?_
  rw [score_is_alike_less_unlike, score_is_alike_less_unlike, ← hg x, h, hk]

/-- And a step that changes no bill and goes with the knock leaves the way round as it was. -/
theorem and_back (k f : (S → Bool) → S → Bool) (h : KeepsTheBill f) (hk : ∀ o, f (k o) = k (f o)) : KeepsTheWayRound k f :=
  fun o o' => by rw [← hk, h]

end APFSib.HoldFromTheBill
