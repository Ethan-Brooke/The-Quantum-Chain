/-
name: APFSEO_AQuestionOfOneRingsOutputsAndAQuestionOfTwoDrives
title: A question of one rings outputs and a question of two drives
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: referenceGate, ofDrives. Each as a function of two bits.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheQuestionWhetherTheTwoDrivesDiffer
import Theorems.Thm_APFSEO_A_question_answered_yes_leaves_a_mark_that_stays_while_the_rings_turn_on_though_the_thing_it_said_may_no_longer_be_true

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

open APFSib.Basement

/-- First try the original suggestion, the two gates of a single ring.
    A kept agreement answers a genuine joint question at one instant. -/
def referenceGate (b : Bool) (o : PairState) := o (0,b)

def ofDrives (F : Bool → Bool → Bool) (o : PairState) := F (driveAt 0 o) (driveAt 1 o)

end ReentryStudy
