/-
name: APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
title: The effective group of one ring, and of one ring turned alone, as the rotations of a real pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. the_effective_group_of_a_ring_is_the_circle, the_effective_group_of_a_ring_is_SO2: the settled families that keep a ring to itself, told apart by how
    they turn it.
 2. the_effective_group_of_a_ring_turned_alone_is_SO2: the same for the loops that turn one ring and leave the others.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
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

/-- **6. One ring's effective group is the circle, exactly.** The settled families that keep a ring to itself, told apart by
nothing but how they turn it, are the circle. -/
noncomputable def the_effective_group_of_a_ring_is_the_circle (r : Fin n) :
    (SettledAlone r ⧸ (ringSettledAt r).ker) ≃* Circle :=
  QuotientGroup.quotientKerEquivOfSurjective _ (every_turn_of_a_ring_is_settled_at r)

end

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **4. One ring's effective group is `SO(2)`, exactly.** -/
noncomputable def the_effective_group_of_a_ring_is_SO2 (r : Fin n) :
    (SettledAlone r ⧸ (ringSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  (the_effective_group_of_a_ring_is_the_circle r).trans circle_is_the_rotations

end

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- **2. One ring turned alone has `SO(2)` for its effective group, exactly,** with nothing counted as nothing but what no
completed score sees. -/
noncomputable def the_effective_group_of_a_ring_turned_alone_is_SO2 (r : Fin n) :
    (SettledOne r ⧸ (oneSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (every_turn_of_the_one_ring_is_settled_at r)).trans circle_is_the_rotations

end

end APFSib.K3OnTheOccupant
