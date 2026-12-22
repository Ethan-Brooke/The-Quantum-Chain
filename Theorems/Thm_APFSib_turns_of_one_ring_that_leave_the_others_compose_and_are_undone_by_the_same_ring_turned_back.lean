/-
name: APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
title: Turns of one ring that leave the others compose, and are undone by the same ring turned back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 turnOne_mul, turnOne_one, turnOne_adj, turnOne_keeps: one ring turned and the others left; two such in a row, none, one walked back, and that it keeps the ring.
note: Set apart because the definition of the families that turn one ring alone uses them. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

theorem turnOne_mul (r : Fin n) (z z' : ℂ) : turnOne r z * turnOne r z' = turnOne r (z * z') := by
  rw [turnOne, turnOne, turnOne, diagonal_mul_diagonal]; congr 1; funext s; split_ifs <;> simp

theorem turnOne_one (r : Fin n) : turnOne r 1 = (1 : Mt n) := by
  rw [turnOne, ← diagonal_one]; congr 1; funext s; split_ifs <;> rfl

theorem turnOne_adj (r : Fin n) (z : ℂ) : (turnOne r z)ᴴ = turnOne r (star z) := by
  rw [turnOne, turnOne, diagonal_conjTranspose]; congr 1; funext s; rw [Pi.star_apply]; split_ifs <;> simp

theorem turnOne_keeps (r : Fin n) (z : ℂ) : turnOne r z *ᵥ (Pi.single r 1 : Fin n → ℂ) = z • Pi.single r 1 := by
  funext s; simp only [turnOne, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s = r <;> simp [hs]

end APFSib.K3OnTheOccupant
