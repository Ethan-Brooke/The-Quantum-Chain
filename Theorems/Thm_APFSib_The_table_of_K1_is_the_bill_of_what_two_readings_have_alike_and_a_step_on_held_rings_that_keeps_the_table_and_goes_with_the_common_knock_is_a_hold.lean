/-
name: APFSib_The_table_of_K1_is_the_bill_of_what_two_readings_have_alike_and_a_step_on_held_rings_that_keeps_the_table_and_goes_with_the_common_knock_is_a_hold
title: The table of K1 is the bill of what two readings have alike, and a step on held rings that keeps the table and goes with the common knock is a hold
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 two_readings_as_numbers, K1s_table_is_the_bill, keeps_the_table_is_keeps_the_bill, what_keeps_the_table_and_the_knock_is_a_hold.
note: On held rings only. Call 8 and records 165 and 193 stay in the count (Auditor 309). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AStepOnTheReadingsThatKeepsTheTableOfK1
import Theorems.Thm_APFSib_The_holds_of_n_held_rings_are_exactly_the_steps_that_change_no_bill_of_two_readings_or_of_one_with_the_other_knocked_and_the_mirror_changes_only_the_second
import Theorems.Thm_APFSib_The_two_ended_score_is_what_completed_runs_pay_and_the_only_additive_reading_of_matrices_that_says_so_and_the_words_of_K2_and_K3_and_K5_that_carry_it_are_bills
import Definitions.Def_APFSib_TheMirrorOnOneRing

set_option autoImplicit false

namespace APFSib.SaidInBills

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K2OnTheOccupant APFSib.K1OnNRings APFSib.K1FromTheTable Matrix

open APFSib.HoldFromTheBill hiding score alike

open APFSib.RingsFromTheKnock

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

theorem two_readings_as_numbers (o p : Outs n) : twoEnded (phases p) (phases o) 1 = HoldFromTheBill.score o p / 2 := by
  have h : ∀ r, ((starRingEnd ℂ) (phases o r) * phases p r).re = (∑ b : Bool, sg (o (r, b)) * sg (p (r, b))) / 2 := fun r => by
    rw [Fintype.sum_bool]
    simp only [phases]
    cases o (r, false) <;> cases o (r, true) <;> cases p (r, false) <;> cases p (r, true) <;> norm_num [ph, sg]
  show (star (phases o) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ phases p)).re = _
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum, HoldFromTheBill.score, Fintype.sum_prod_type, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => h r

include hT in
/-- **8. K1's table is the bill.** What is paid when one reading is tested for another, with nothing done between, is epsilon for
each output the two have alike, less half of the most it could be. -/
theorem K1s_table_is_the_bill (o p : Outs n) : runScore eps T [o] [[]] [p] = eps * ((HoldFromTheBill.alike o p : ℝ) - n) := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  have h0 : runNum [([] : List (RMove n))] = 1 := by rw [of_one_run]; rfl
  rw [runScore_eq eps T hT, one, one, h0, two_readings_as_numbers, score_is_alike_less_unlike]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

include heps hT in
theorem keeps_the_table_is_keeps_the_bill (f : Outs n → Outs n) : KeepsK1sTable eps T f ↔ KeepsTheBill f := by
  refine forall_congr' fun o => forall_congr' fun p => ?_
  rw [K1s_table_is_the_bill eps T hT, K1s_table_is_the_bill eps T hT]
  constructor
  · intro h
    have := mul_left_cancel₀ heps.ne' h
    exact_mod_cast (by linarith : (HoldFromTheBill.alike (f o) (f p) : ℝ) = HoldFromTheBill.alike o p)
  · intro h; rw [h]

include heps hT in
/-- **9. Record 193's first clause follows from the rest of it.** On `n` held rings, any step at all that respects the common knock and keeps K1's
table is a rearrangement of the listed outputs, each turned over or not: exactly a hold of the tree, and it has a way back. -/
theorem what_keeps_the_table_and_the_knock_is_a_hold (f : Outs n → Outs n) :
    (KeepsK1sTable eps T f ∧ ∀ o, f (cknock o) = cknock (f o)) ↔ ∃ h : Hold n, f = h.act := by
  rw [keeps_the_table_is_keeps_the_bill eps heps T hT, ← the_holds_are_exactly_the_steps_that_change_neither_bill]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, and_back _ f h1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, it_goes_with_the_knock _ f h1 h2⟩

end APFSib.SaidInBills
