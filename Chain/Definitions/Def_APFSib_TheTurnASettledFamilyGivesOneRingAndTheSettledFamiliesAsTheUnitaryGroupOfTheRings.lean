/-
name: APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
title: The turn a settled family gives one ring, and the settled families as the unitary group of the rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. the_effective_group_is_the_unitary_group: the settled families, two being one when every completed score settles alike, are the unitary group.
 2. ringSettledAt, oneSettledAt: the turn that a settled family gives a ring that it keeps to itself; and that a family of loops of one ring alone gives it.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- **5. The effective group of the whole context, exactly.** The settled families, two being one when every completed score
settles alike, are the unitary group of the rings. Nothing is closed up by hand. -/
noncomputable def the_effective_group_is_the_unitary_group (hn : 1 ≤ n) :
    (Settled n ⧸ (settledAt n).ker) ≃* Matrix.unitaryGroup (Fin n) ℂ :=
  QuotientGroup.quotientKerEquivOfSurjective _ (every_unitary_turn_is_settled_at hn)

/-- The turn that a settled family gives one ring. -/
noncomputable def ringSettledAt (r : Fin n) : SettledAlone r →* Circle where
  toFun s := ⟨((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r, mem_sphere_zero_iff_norm.2 (settled_alone r s).2⟩
  map_one' := by apply Circle.ext; show ((settledAt n 1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r = 1; rw [map_one]; exact one_apply_eq r
  map_mul' s t := by
    apply Circle.ext
    show ((settledAt n (s.1 * t.1) : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r = _ * _
    rw [map_mul]
    have a := congrFun (congrArg (fun v => ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) *ᵥ v) (settled_alone r t).1) r
    simp only [mulVec_smul, Pi.smul_apply, mulVec_single_one, smul_eq_mul] at a
    show (((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) * ((settledAt n t.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n)) r r = _
    rw [mul_comm]; exact a

end

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- The turn that such a family gives the ring. -/
noncomputable def oneSettledAt (r : Fin n) : SettledOne r →* Circle := (ringSettledAt r).comp (Subgroup.inclusion (one_is_alone r))

end

end APFSib.K3OnTheOccupant
