/-
name: APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed
title: The turn whose half has a given slope, and the moves of a context can be listed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. slope: the turn whose half has slope t.
 2. The moves of a context, single knocks and exchanges, can be listed.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- The turn whose half has slope `t`. -/
noncomputable def slope (t : ℝ) : ℂ := (1 + t * Complex.I) ^ 2 / (1 + t ^ 2 : ℝ)

instance : Countable (RMove n) := by
  let f : RMove n → Fin n ⊕ Equiv.Perm (Fin n) := fun k => match k with
    | .knock i => Sum.inl i
    | .exch σ => Sum.inr σ
  refine Function.Injective.countable (f := f) ?_
  intro a b h
  cases a <;> cases b <;> simp [f] at h ⊢ <;> exact h

end APFSib.K3OnTheOccupant
