/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_the_result_statements_for_native_relay_on_a_fixed_flight
title: Result in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Result157.lean and its original source and build records.
statement: The difference is observed by the original field-sensitive make at the same address on the very same flight word. The input-to-lap convention is an offer table. Either lap policy has legitimate flights on both source settings.
-/
import Theorems.Thm_APFSeeker_the_schedule_statements_for_native_relay_on_a_fixed_flight
import Theorems.Thm_APFSeeker_the_offer_statements_for_native_relay_on_a_fixed_flight

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation APFOne.TurnWriter

open Seeker.Dispatch (Room)

open Seeker.Trial150 (Complete)

open Seeker.Signal152 (delivered)

open Seeker.TwoHomes145 (remote)

open Seeker.Offer157 (toReceiver arrival)

namespace Seeker.Result157

/-- At the actual cuts reached by the source preparations of pass 152, a changed
traveling field implies a changed list of field operations. This also applies
when the two words use different tests, memories and kept-address ledgers. -/
theorem changedFieldRequiresChangedActions (n : Fin 4) {g h : Ctx}
    (u : Word Fr gTwo g) (v : Word Fr gTwo h) {x : St g} {y : St h}
    (left : Executes step u (delivered n false) x)
    (right : Executes step v (delivered n true) y)
    (different : x.1.2 ≠ y.1.2) : Schedule157.actions u ≠ Schedule157.actions v := by
  intro same
  apply different
  exact Schedule157.sameField u v
    ((Relay157.sourceField n false).trans (Relay157.sourceField n true).symm) same left right

/-- The difference is observed by the original field-sensitive make at the same
address on the very same flight word. The input-to-lap convention is an offer
table. Either lap policy has legitimate flights on both source settings. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4,
      (∀ (policy : Bool → Bool) (sender : Bool),
        Complete C hr b (toReceiver n sender sender (policy sender)) (arrival n sender (policy sender))) ∧
      (arrival n false false).1.2 ≠ (arrival n true true).1.2 ∧
      FarSignal152.Receipt C hr b ((toReceiver n false false false).append Receiver153.listen)
        (Relay157.finish (arrival n false false)) ∧
      (∀ z : Room, ¬ Executes step Receiver153.listen (arrival n true true) z) := by
  obtain ⟨original,n,arms⟩ := Offer157.named C hc hr b
  refine ⟨original,n,fun policy sender => (arms sender sender (policy sender)).2.1 rfl,?_,
    (arms false false false).2.2 rfl rfl,Offer157.darkListen n true⟩
  intro eq
  have atReceiver := congrArg (fun F : APFPaper6.TwoWaysGrid.JField => F remote remote) eq
  rw [(Offer157.arrivalEntries n false).1,(Offer157.arrivalEntries n true).2] at atReceiver
  exact (by decide : (⟨0,0,0,256⟩,⟨0,-256,0,0⟩) ≠ APFPaper6.TwoWaysGrid.zeroJ) atReceiver

end Seeker.Result157
