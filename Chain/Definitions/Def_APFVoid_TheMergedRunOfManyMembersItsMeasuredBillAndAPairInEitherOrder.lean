/-
name: APFVoid_TheMergedRunOfManyMembersItsMeasuredBillAndAPairInEitherOrder
title: The merged run of many members, its measured bill, and a pair in either order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the Paper 5 merge and paid rereads, Closet void/paper5-merge-rereads, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 opposite: every output reversed. ends: the members' ends. width, merged: the rings of the merged run, and the run from the seat. measured: its bill less half of the whole. pair: one ring and its reverse, in either
 order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheEndOfEachMemberReadByItsPlaceInTheFinishedOutput
import Theorems.Thm_APFVoid_in_Sibs_one_run_each_members_whole_end_is_recovered_from_its_place_in_the_finished_output_and_the_order_of_the_members_changes_one_paid_answer

set_option autoImplicit false

namespace Astra.MergeReread

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.K1OnNRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K2OneRun APFSib.K1Experiments

open APFSib.K2Readout

variable {n : ℕ}

def opposite (z : Outs n) : Outs n := fun i => !(z i)

def ends (L : Members n) := L.map (fun b => doneTo b.1 b.2)

abbrev width (L : Members n) := rings n L.length

noncomputable def merged (L : Members n) : Word Fr (width L) (width L) :=
  after [fromSeat (start L)] (testWord (allRuns L) (marked (finish L)))

/-- The measured value uses only the bill of this word and the bill of the
whole context. There is no family reading or multiplicity premise. -/
noncomputable def measured (e : NNReal) (L : Members n) : ℝ :=
  (calibration e (width L) (resource (width L) ⟨_,merged L⟩) : ℝ) -
    (calibration e (width L) (resource (width L) (whole (width L)).val) : ℝ) / 2

def pair (b : Bool) : Members 1 := [([],fun _ => b),([],fun _ => !b)]

end Astra.MergeReread
