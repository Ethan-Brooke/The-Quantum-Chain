/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_a_common_half_turn_preserves_the_K5_matrix_and_the_entire_profile_but_reverses_the_fixed_reference_answer
title: A common half turn preserves the K5 matrix and the entire profile but reverses the fixed reference answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: A common half turn preserves the K5 matrix and the entire profile but reverses the fixed reference answer. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoWaysToPresentTheServedRingsAndTheQuestionAtTheDestination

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
open APFTwoG.KFiveReading

theorem reverseNumber {a : Pair} (h : paired x a) (d : paired y (jPhase (jPhase a))) :
    asOne y = gmul (-1) 0 (asOne x) := by
  unfold asOne
  rw [readAt _ _ d,readAt _ _ h]
  clear h d
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

theorem negativeMatrix (q : NumG) : matrixOf (gmul (-1) 0 q) = matrixOf q := by
  have e : cpart (gmul (-1) 0 q) = -cpart q := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [cpart,gmul]
  unfold matrixOf
  rw [e]
  ext i j
  simp [Matrix.vecMulVec]

theorem invisible {a : Pair} (h : paired x a) (d : paired y (jPhase (jPhase a)))
    (rec : Rc → Bool) (k : Fin 3) :
    matrixOf (asOne x) = matrixOf (asOne y) ∧
    APFTwoG.MarkWorld.InClass k (rec,asOne x) = APFTwoG.MarkWorld.InClass k (rec,asOne y) ∧
    APFB01.physicalClass (APFTwoG.MarkWorld.InClass k) (rec,asOne x) =
      APFB01.physicalClass (APFTwoG.MarkWorld.InClass k) (rec,asOne y) := by
  have f : matrixOf (asOne x) = matrixOf (asOne y) := by
    rw [reverseNumber h d,negativeMatrix]
  refine ⟨f,?_,(APFSib.TheK5EndOnTwoGaussianNumbers.the_K5_end).2.2.2.2.1 k rec _ _ f⟩
  rw [reverseNumber h d]
  exact (a_state_and_its_number_times_a_nonzero_gaussian_integer_have_one_profile
    (-1) 0 (by decide) k (rec,asOne x)).symm

theorem readsSign {a : Pair} (h : served C hr b u x a) (p : V3)
    (ψ : V3 → Num4) (e : ψ p = reading x) :
    reference p ψ = 2 * (reading x).r ∧ (reference p ψ < 0 ↔ allowed C b u) := by
  have m : reference p ψ = 2 * (reading x).r :=
    (APFSib.TwentyNovember.the_four_parts_are_read_now_against_four_unit_fields p ψ).1.trans
      (congrArg (fun q : Num4 => 2*q.r) e)
  refine ⟨m,?_⟩
  rw [m,readAt x _ h.2.2]
  refine Iff.trans ?_ (fixedRead h).1.symm
  unfold opens
  clear h
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

end Seeker.Destination291
