/-
name: APFSib_TheRingsOfTwoOccupantsInOneContextNumberedByTheCombinationsOfTheirSides
title: The rings of two occupants in one context, numbered by the combinations of their sides
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one context, Closet 06955c303, 23 December 2026, on the author's word to him of 07:47, "yes - but i want p10 derived"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 numbered: the rings, numbered as the rings of one context of two members.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoOccupantsInOneContextWithRingsThatRunThroughItsPotentialStates
import Definitions.Def_APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo
import Theorems.Thm_APFSib_if_the_rings_of_two_in_one_context_run_through_every_potential_state_and_no_record_tells_two_at_one_state_apart_there_is_one_ring_at_each_and_it_is_of_both
import Theorems.Thm_APFSib_the_four_rings_of_one_context_held_as_pairs_of_its_two_members_read_pairOf_and_a_step_of_either_is_the_one_quarter_turn_of_whatever_joint_it_reads

set_option autoImplicit false

namespace APFSib.OneRingForEachCombination

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.OneContextIsP10

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

variable {m n : ℕ} {Pot Ring K V : Type*}

variable {side₁ : Pot → Fin m} {side₂ : Pot → Fin n} {through : Ring → Pot} {first second : Ring → Prop} {ρ : K → Ring → V}

/-- the rings, numbered as the rings of one context of two members -/
noncomputable def numbered (h : InOneContext side₁ side₂ through first second ρ) (o : NothingMore side₁ side₂) :
    Ring ≃ Fin (m * n) := (Equiv.ofBijective _ (one_ring_for_each_combination h o)).trans ringAt

end APFSib.OneRingForEachCombination
