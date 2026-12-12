/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_midpoint_has_a_new_address_on_the_five_key_input
title: The phase-one midway entry is outside the original five-key history and is blank in its reached book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original B06 word, actual fourth-address make, close of the first side, and Paper 1 Supplement v9.28.
status: Original selected histories in the supplied world.
statement: The midpoint address is distinct from all five previous addresses. At the actual input to the partial word it is blank.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheOriginalMidwayWriteAndClosingRead
import Theorems.Thm_APFSeeker_a_direct_two_place_corner_is_recordable_on_the_original_serving_history

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (flatFinish)
open Seeker.Radius102 (test probeKey)

namespace Seeker.Trial125

private theorem different (q : V3) : Mid125.entry q ≠ Record119.entry q := by
  simp [Mid125.entry,Record119.entry,TiedGrid.wayRec,TwoWaysGrid.recAt,TwoWays.axisOf]

theorem newAddress (q : V3) :
    Mid125.key q ∉ insert (Close124.key site true) (insert (probeKey .first q) keys) := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [Mid125.key,Mid125.entry,Close124.key,Close124.entry,probeKey,
    TickOrbit101.phase,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt,TwoWays.axisOf]

theorem initiallyBlank (q : V3) (b : Bool) (m : Contact.Memory) {z : Room}
    (made : Executes step (test .first q) (Reuse116.finish b .onward (flatFinish m)) z) :
    (Close124.result site true (Action123.next z)).1.1 (Mid125.entry q) = false := by
  change Function.update z.1.1 (Close124.entry site true) true (Mid125.entry q) = false
  rw [Function.update_of_ne (by simp [Mid125.entry,Close124.entry,TiedGrid.wayRec,TwoWaysGrid.recAt])]
  rw [Record119.elsewhere q made _ (different q)]
  cases b <;> rfl

end Seeker.Trial125
