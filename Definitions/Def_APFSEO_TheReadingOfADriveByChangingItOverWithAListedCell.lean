/-
name: APFSEO_TheReadingOfADriveByChangingItOverWithAListedCell
title: The reading of a drive by changing it over with a listed cell
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: flipWire, flipCell, flipFrag, probe, jointStep, moved. And one common turn as two wires.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheQuestionOfTheReferenceRingsOwnTwoOutputs
import Theorems.Thm_APFSEO_What_the_original_pair_allows_tells_everything_the_rebuilt_pair_does_and_more_for_one_question_of_the_reference_rings_two_outputs_shows_the_common_turn

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

def flipWire : Wire2 :=
  (fun i => if i = 0 then .var 2 else .var 1,
   fun j => if j = 0 then .var 0 else .var (2+j.val))

def flipCell (z : Mem) : Mem := runWire G.dims flipWire z

def flipFrag : APFMark.Words.Fr G G := .wire G flipWire

/-- Swap the first listed cell and the drive, read the listed cell, swap back. -/
def probe (w : W) : W := .cons flipFrag (.cons (.read G 0) (.cons flipFrag w))

def jointStep (w : W) : W := .cons left (.cons right w)

def moved (z : Mem) := runWire G.dims knockSecondWire (runWire G.dims knockFirstWire z)

end ReentryStudy
