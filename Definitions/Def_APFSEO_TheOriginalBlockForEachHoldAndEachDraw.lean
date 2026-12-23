/-
name: APFSEO_TheOriginalBlockForEachHoldAndEachDraw
title: The original block for each hold and each draw
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: okHold, okDraw, heldNext, setBit, drawnNext, block, program. And the word made of them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheRecordBookInTwoListedCellsAndTheWordThatAsksAndPutsBack
import Theorems.Thm_APFSEO_The_book_of_the_rebuilt_pair_can_be_kept_in_the_two_listed_cells_and_a_question_of_book_and_rings_is_asked_with_the_first_drive_as_the_only_scratch_place_and_then_put_back

set_option autoImplicit false

set_option linter.unnecessarySeqFocus false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside LawsOfForm

def okHold (h : Hold 2) : Question := fun B => guardFor B h

def okDraw (p : Rd 1) : Question := fun _ o => relative o p

noncomputable def heldNext (h : Hold 2) (z : Mem) :=
  runAll (wires h) (repaired (okHold h) h.σ z)

def setBit (p : Rd 1) : Wire2 :=
  (fun i => if i = (if p.2 then 1 else 0) then .cross .blank else .var i.val,
    fun j => .var (2+j.val))

def drawnNext (p : Rd 1) (z : Mem) :=
  runWire G.dims (setBit p) (repaired (okDraw p) 1 z)

/-- The same block is used wherever a given operation occurs. -/
noncomputable def block : Fr 1 1 → W → W
  | .hold h, v => withCheck (okHold h) h.σ (prepend (wires h) v)
  | .draw p, v => withCheck (okDraw p) 1 (.cons (.wire G (setBit p)) v)

noncomputable def program (l : List (Fr 1 1)) : W := l.foldr block (.nil G)

end WireCheck
