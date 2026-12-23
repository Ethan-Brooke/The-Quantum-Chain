/-
name: APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo
title: A family of readings of two rings read as a number, and one of four rings read as a joint of two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, two members of one context, the shortest form of the full argument, Closet 73118a32a, 23 December 2026, on the author's word to him of 07:22, "Yes"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Reads: a family of readings of two rings reads as four whole numbers. ReadsJoint: one of four rings reads as a joint of two. done: one hold done to every reading of a family.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FormalSumsOfAMembersRunsDoneOnTheContextOneMembersRunsAfterTheOthersAndFamiliesTakenPairByPair
import Definitions.Def_APFSib_TwoAtOnePlaceAsOneOccupantWithOneOwnStep
import Theorems.Thm_APFSib_the_two_members_readouts_commute_share_one_quarter_turn_and_generate_every_readout_and_the_composite_is_the_whole_complex_tensor_product
import Theorems.Thm_APFSib_if_two_at_one_place_are_one_occupant_each_takes_one_own_step_forward_or_back_so_the_steps_are_the_same_or_the_one_still_says_who_stepped

set_option autoImplicit false

namespace APFSib.OneContextIsP10

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

/-- a family of readings of two rings reads as the four whole numbers `x` -/
def Reads (F : List (Outs 2)) (x : Num4) : Prop :=
  famNum F 0 = (x.r : ℂ) + x.x * Complex.I ∧ famNum F 1 = (x.y : ℂ) + x.z * Complex.I

/-- a family of readings of one context of four rings reads as a joint of two -/
def ReadsJoint (Q : List (Outs (2 * 2))) (J : Joint2) : Prop :=
  famNum Q (ringAt (0, 0)) = (J.1.r : ℂ) + J.1.x * Complex.I ∧ famNum Q (ringAt (0, 1)) = (J.1.y : ℂ) + J.1.z * Complex.I ∧
  famNum Q (ringAt (1, 0)) = (J.2.r : ℂ) + J.2.x * Complex.I ∧ famNum Q (ringAt (1, 1)) = (J.2.y : ℂ) + J.2.z * Complex.I

/-- one hold done to every reading of a family -/
def done (h : Hold (2 * 2)) (Q : List (Outs (2 * 2))) : List (Outs (2 * 2)) := Q.map h.act

end APFSib.OneContextIsP10
