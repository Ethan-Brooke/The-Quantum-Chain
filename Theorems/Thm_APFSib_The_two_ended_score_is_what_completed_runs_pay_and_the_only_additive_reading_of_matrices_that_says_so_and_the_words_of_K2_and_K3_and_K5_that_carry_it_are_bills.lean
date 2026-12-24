/-
name: APFSib_The_two_ended_score_is_what_completed_runs_pay_and_the_only_additive_reading_of_matrices_that_says_so_and_the_words_of_K2_and_K3_and_K5_that_carry_it_are_bills
title: The two ended score is what completed runs pay and the only additive reading of matrices that says so, and the words of K2 and K3 and K5 that carry it are bills
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, record 165 tested (Closet sib/Research/The_raw_form_2026-12-23), 23 December 2026, 18:22. Research, carried under record 196. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_two_ended_score_is_a_bill_and_nothing_more, the_density_in_bills, the_state_in_bills, the_formal_score_in_bills, the_table_in_bills.
note: Record 165 stays in the count. K2, K3 and K5 are not restated here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings

set_option autoImplicit false

namespace APFSib.SaidInBills

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K2OnTheOccupant APFSib.K1OnNRings APFSib.K1FromTheTable Matrix

variable {n : ℕ}

/-- One run is a family of one. -/
theorem of_one_run (w : List (RMove n)) : runNum [w] = ract w := by simp [runNum]

/-- Two readings of matrices that add, and agree on every single run, are one: the runs reach every matrix. -/
theorem told_by_the_runs (g g' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) (h : ∀ w : List (RMove n), g (ract w) = g' (ract w)) : g = g' := by
  have h1 : g.comp (mat n).toLinearMap = g'.comp (mat n).toLinearMap := by
    refine MonoidAlgebra.lhom_ext' fun w => LinearMap.ext_ring ?_
    have : mat n (MonoidAlgebra.single w (1 : ℝ)) = ract w.toList := by
      simp only [mat, MonoidAlgebra.lift_single, one_smul]; rfl
    simpa [this] using h w.toList
  refine LinearMap.ext fun M => ?_
  obtain ⟨X, rfl⟩ := mat_onto M
  exact congrArg (fun f : Formal n →ₗ[ℝ] ℝ => f X) h1

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

include heps hT in
/-- **1. The two-ended score is a bill, and nothing more.** Between any family of preparations and any family of tests it is the one
reading of matrices that adds and that gives, on every family of runs, what the completed runs pay, over epsilon. -/
theorem the_two_ended_score_is_a_bill_and_nothing_more (E P : List (Outs n)) :
    (∀ S : List (List (RMove n)), twoEnded (famNum P) (famNum E) (runNum S) = runScore eps T E S P / eps) ∧
      ∀ g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ, (∀ S : List (List (RMove n)), g (runNum S) = runScore eps T E S P / eps) →
        g = twoEnded (famNum P) (famNum E) := by
  have h : ∀ S : List (List (RMove n)), twoEnded (famNum P) (famNum E) (runNum S) = runScore eps T E S P / eps := fun S => by
    rw [runScore_eq eps T hT, mul_div_cancel_left₀ _ heps.ne']
  exact ⟨h, fun g hg => told_by_the_runs _ _ fun w => by rw [← of_one_run, hg, h]⟩

include heps hT in
/-- **2. How large a family is,** is what it pays when it is tested against itself with nothing done, over epsilon. -/
theorem how_large_a_family_is (P : List (Outs n)) : twoEnded (famNum P) (famNum P) 1 = runScore eps T P [[]] P / eps := by
  rw [← (the_two_ended_score_is_a_bill_and_nothing_more eps heps T hT P P).1 [[]], of_one_run]; rfl

include heps hT in
/-- **3. The density K5 speaks of,** in bills. -/
theorem the_density_in_bills (P : Prep n) :
    density P = (runScore eps T P.1 [[]] P.1 / eps)⁻¹ • vecMulVec (famNum P.1) (star (famNum P.1)) := by
  rw [← how_large_a_family_is eps heps T hT]; rfl

include heps hT in
/-- **4. The state K2 speaks of,** in bills: on a family of runs it is what the completed runs pay, over what they pay with nothing done;
and it is the only reading that adds and says so. -/
theorem the_state_in_bills (P : Prep n) :
    (∀ S : List (List (RMove n)), stateOf P (runNum S) = runScore eps T P.1 S P.1 / runScore eps T P.1 [[]] P.1) ∧
      ∀ g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
        (∀ S : List (List (RMove n)), g (runNum S) = runScore eps T P.1 S P.1 / runScore eps T P.1 [[]] P.1) → g = stateOf P := by
  have h : ∀ S : List (List (RMove n)), stateOf P (runNum S) = runScore eps T P.1 S P.1 / runScore eps T P.1 [[]] P.1 := fun S => by
    show (twoEnded (famNum P.1) (famNum P.1) 1)⁻¹ • twoEnded (famNum P.1) (famNum P.1) (runNum S) = _
    rw [how_large_a_family_is eps heps T hT, (the_two_ended_score_is_a_bill_and_nothing_more eps heps T hT P.1 P.1).1 S, smul_eq_mul]
    have := heps.ne'
    field_simp
  exact ⟨h, fun g hg => told_by_the_runs _ _ fun w => by rw [← of_one_run, hg, h]⟩

include hT in
/-- **5. The score of a formal sum K2 speaks of,** in bills: on one run it is what the completed run pays. -/
theorem the_formal_score_in_bills (e p : Outs n) (w : List (RMove n)) : formalScore eps e p (run w) = runScore eps T [e] [w] [p] := by
  have h := runScore_eq eps T hT [e] [w] [p]
  rw [of_one_run] at h
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  rw [one, one] at h
  rw [h]
  have : mat n (run w) = ract w := by simp only [mat, run, MonoidAlgebra.lift_of]; rfl
  show eps • twoEnded (phases p) (phases e) (mat n (run w)) = _
  rw [this, smul_eq_mul]

include heps hT in
/-- **6. The table K3 speaks of,** in bills. -/
theorem the_table_in_bills (o p : Outs n) (S : List (List (RMove n))) :
    APFSib.K3OnTheOccupant.table n (runNum S) o p = runScore eps T [o] S [p] / eps := by
  rw [← (the_two_ended_score_is_a_bill_and_nothing_more eps heps T hT [o] [p]).1 S]
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  rw [one, one]; rfl

end APFSib.SaidInBills
