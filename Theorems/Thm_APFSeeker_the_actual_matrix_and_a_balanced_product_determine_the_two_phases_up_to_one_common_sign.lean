/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_the_actual_matrix_and_a_balanced_product_determine_the_two_phases_up_to_one_common_sign
title: The actual matrix and a balanced product determine the two phases up to one common sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: The actual matrix and a balanced product determine the two phases up to one common sign. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_even_together_the_balanced_joint_and_the_matrix_miss_the_absolute_sign_on_the_original_trial
import Definitions.Def_APFSeeker_TheTwoPhaseSumAndTheOffDiagonalEntryOfTheOneWayReading

set_option autoImplicit false

namespace Seeker.Destination291

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Way278 (Distinction)
open APFPaper6.TurnRule3 (V3 Num4)
open APFTwoG (NumG)
open APFTwoG.TwoWays (Joint2 pairOf quarter jquarter)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open APFTwoG.Place (cpart)
open APFSib.TwentyNovember (countAt ticks)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}
theorem embedTurn : follows embedding := by
  intro i
  fin_cases i <;> rfl

theorem topIff (a d : Pair) : top a = top d ↔ total a = total d := by
  revert a d
  decide +kernel

theorem integerEntry {a : Pair} (h : paired x a) :
    (matrixOf (asOne x) 0 1).re = (crossEntry a).1 ∧
    (matrixOf (asOne x) 0 1).im = (crossEntry a).2 := by
  unfold asOne
  rw [readAt _ _ h]
  simp [matrixOf,crossEntry,Matrix.vecMulVec_apply,cpart,sub_eq_add_neg,add_comm]

theorem entryEqual {a d : Pair} (h : paired x a) (k : paired y d)
    (e : matrixOf (asOne x) = matrixOf (asOne y)) : crossEntry a = crossEntry d := by
  have t := integerEntry h
  rw [e] at t
  have f := integerEntry k
  exact Prod.ext (Int.cast_injective (t.1.symm.trans f.1))
    (Int.cast_injective (t.2.symm.trans f.2))

theorem twoChoices (a d : Pair) :
    total a = total d ∧ crossEntry a = crossEntry d ↔ d = a ∨ d = jPhase (jPhase a) := by
  revert a d
  decide +kernel

theorem classification {a d : Pair} (h : paired x a) (k : paired y d) (p q : V3) :
    separate embedding embedding a = separate embedding embedding d ∧
    matrixOf (asOne x) = matrixOf (asOne y) ↔ d = a ∨ d = jPhase (jPhase a) := by
  constructor
  · rintro ⟨e,r⟩
    refine (twoChoices a d).mp ⟨(topIff a d).mp ?_,entryEqual h k r⟩
    unfold top
    rw [e]
  · rintro (rfl | rfl)
    · refine ⟨rfl,?_⟩
      unfold asOne
      rw [readAt _ _ h,readAt _ _ k]
    · exact ⟨jointFixed p q embedding embedding embedTurn embedTurn a,
        (invisible h k (fun _ => false) 0).1⟩

end Seeker.Destination291
