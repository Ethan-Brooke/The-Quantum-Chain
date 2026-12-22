/-
name: APFBuilder_TheInputOfARingAndTheWireThatDrawsOneRingOverTheOther
title: The input of a ring, and the wire that draws one ring over the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: definitions only.
statement: in words.
 1. drive: what the cell inside a place's mark reads. copyWire: the second place drawn over the first, cell for cell.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFourOutputsOfTheTwoModulatorsAndTwoStatesAtRest
import Definitions.Def_APFBuilder_HeldRingsMadeOfMarksTheOriginalMemoryAsTwoOfThemAndWhatItIsForWiresToRunAHold
import Theorems.Thm_APFBuilder_the_memory_of_two_modulators_at_rest_is_a_state_of_two_held_rings_with_no_mark_lost_and_every_hold_is_run_by_wires_of_the_original_context

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open LawsOfForm APFPaper1.Continuation APFB06 APFMark.Inside APFMark.Wired

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd)

section Old

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- The drive of a ring: what the cell inside its place's mark reads. The old list's side of a place is read off it. -/
def drive (z : MarkRing) : Bool := (readsCell z.1).1

/-- The second place drawn over the first, cell for cell, as one wire of the original context. -/
def copyWire : Wire twoModulators.dims :=
  (fun _ => .var 1, fun j => .var (2 + if j.val < 9 then j.val + 9 else j.val))

end Old

end APFBuilder.OccupantRebuilt
