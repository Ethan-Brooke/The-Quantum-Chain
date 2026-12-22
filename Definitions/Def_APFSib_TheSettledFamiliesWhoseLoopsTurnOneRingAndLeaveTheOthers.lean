/-
name: APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
title: The settled families whose loops turn one ring and leave the others
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 SettledOne: the settled families whose every loop turns ring r by some number and leaves the other rings.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- The settled families whose loops all turn ring `r` and leave the others. -/
def SettledOne (r : Fin n) : Subgroup (Settled n) where
  carrier := {s | ∀ k, ∃ z : ℂ, doing s.1 k = turnOne r z}
  one_mem' := fun k => ⟨1, (turnOne_one r).symm⟩
  mul_mem' := by
    intro s t hs ht k
    obtain ⟨z, hz⟩ := hs k
    obtain ⟨z', hz'⟩ := ht k
    exact ⟨z * z', by show doing s.1 k * doing t.1 k = _; rw [hz, hz', turnOne_mul]⟩
  inv_mem' := by
    intro s hs k
    obtain ⟨z, hz⟩ := hs k
    exact ⟨star z, by show (doing s.1 k)ᴴ = _; rw [hz, turnOne_adj]⟩

end APFSib.K3OnTheOccupant
