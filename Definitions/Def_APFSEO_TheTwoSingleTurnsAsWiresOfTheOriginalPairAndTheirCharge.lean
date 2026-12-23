/-
name: APFSEO_TheTwoSingleTurnsAsWiresOfTheOriginalPairAndTheirCharge
title: The two single turns as wires of the original pair and their charge
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: G, Mem, W, Wire2, right, left, emptyMem, charge, start. And a word that starts with three of them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side
import Definitions.Def_APFSEO_EveryStepFollowedByACommonQuarterTurnOfThePair
import Theorems.Thm_APFSEO_The_two_runs_are_told_apart_as_well_when_the_whole_pair_takes_a_common_quarter_turn_after_every_step

set_option autoImplicit false

set_option linter.unnecessarySeqFocus false

namespace WireCheck

open APFPaper1.Continuation APFMark.Inside APFMark.Wired LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld APFSib.K1Experiments

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open RingExperiment RawRotation

abbrev G := twoModulators

abbrev Mem := APFMark.Inside.St G

abbrev W := Word APFMark.Words.Fr G G

abbrev Wire2 := Wire G.dims

def right : APFMark.Words.Fr G G := .wire G knockSecondWire

def left : APFMark.Words.Fr G G := .wire G knockFirstWire

def emptyMem : Mem := (fun _ => Form.blank,fun _ => Form.blank)

noncomputable def charge (w : W) := APFMark.Words.resource G ⟨G,w⟩

def start (w : W) : W := .cons right (.cons left (.cons right w))

end WireCheck
