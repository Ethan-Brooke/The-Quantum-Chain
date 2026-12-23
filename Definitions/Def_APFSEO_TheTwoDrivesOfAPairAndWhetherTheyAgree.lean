/-
name: APFSEO_TheTwoDrivesOfAPairAndWhetherTheyAgree
title: The two drives of a pair and whether they agree
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: driveAt, advance, pin, tied. Read off each ring's own two outputs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Definitions.Def_APFB06_JointByTheTie
import Definitions.Def_APFSEO_TheQuestionOfTheReferenceRingsOwnTwoOutputs
import Theorems.Thm_APFSEO_What_the_original_pair_allows_tells_everything_the_rebuilt_pair_does_and_more_for_one_question_of_the_reference_rings_two_outputs_shows_the_common_turn

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

open APFSib.Basement

/-- The two drives are read off their own gates. -/
def driveAt (i : Fin 2) (o : PairState) := decide (o (i,false) = o (i,true))

def advance : PairState → PairState := cknock

def pin (f : PairState → Bool) (b : Bool) (o : PairState) := f o = b

def tied (o : PairState) : Bool := decide (driveAt 0 o = driveAt 1 o)

end ReentryStudy
