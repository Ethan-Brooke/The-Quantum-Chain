/-
name: APFSEO_AnyNumberOfCommonTurnsAsOneWord
title: Any number of common turns as one word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: turns. Each of two wires.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheReadingOfADriveByChangingItOverWithAListedCell
import Theorems.Thm_APFSEO_On_the_original_pair_the_first_drive_can_be_read_at_one_unit_and_put_back_as_it_was_so_that_every_word_may_follow_and_a_common_turn_after_it_brings_the_bill_to_two

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

def turns : ℕ → W → W
  | 0,w => w
  | n+1,w => jointStep (turns n w)

end ReentryStudy
