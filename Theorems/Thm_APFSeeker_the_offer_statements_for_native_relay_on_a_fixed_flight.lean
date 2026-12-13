/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_the_offer_statements_for_native_relay_on_a_fixed_flight
title: Offer in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Offer157.lean and its original source and build records.
statement: Failure of the same positive writer is an execution obstruction at the reached cut. The existing home service has already succeeded on either arm.
-/
import Definitions.Def_APFSeeker_TheOfferForNativeRelayOnAFixedFlight

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFPaper6 APFOne.TurnWriter

open Seeker.Dispatch (Room)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.TwoHomes145 (remote)

open Seeker.Signal152 (delivered)

open Seeker.NativeFlight134 (flight endRoom)

open Seeker.Gate157 (setup prepRoom)

namespace Seeker.Offer157

theorem writerIff (n : Fin 4) (sender extra : Bool) :
    runs (writer remote) (arrival n sender extra) ↔ extra = false := by
  cases extra with
  | false => exact ⟨fun _ => rfl,fun _ => Relay157.ready n sender⟩
  | true =>
    have dark := DarkPrep157.noWriter _ 0 (-4) 0 4 (Relay157.sourceField n sender)
    exact ⟨fun h => (dark h).elim,fun h => Bool.noConfusion h⟩

theorem arrivalEntries (n : Fin 4) (sender : Bool) :
    (arrival n sender false).1.2 remote remote = (⟨0,0,0,256⟩,⟨0,-256,0,0⟩) ∧
    (∀ q, (arrival n sender true).1.2 remote q = TwoWaysGrid.zeroJ) := by
  refine ⟨Relay157.remoteJoint n sender,fun q => ?_⟩
  change (endRoom (FieldLap130.afterLap true (delivered n sender))).1.2 remote q = _
  rw [PhaseTest134.reachedField]
  change Field134.out (Field134.oneLap true (delivered n sender).1.2) remote q = _
  rw [Relay157.sourceField]
  exact DarkPrep157.row 0 (-4) 0 4 q

/-- Failure of the same positive writer is an execution obstruction at the
reached cut. The existing home service has already succeeded on either arm. -/
theorem darkListen (n : Fin 4) (sender : Bool) (z : Room) :
    ¬ Executes step Receiver153.listen (arrival n sender true) z := by
  intro h
  obtain ⟨_,⟨_,make,_⟩,_⟩ := (executes_append step _ _ _ _).mp h
  exact Bool.noConfusion ((writerIff n sender true).mp make.1)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4, ∀ sender offer extra : Bool,
      (InClass C gTwo (launch b) ⟨gTwo,toReceiver n sender offer extra⟩ ↔ offer = sender) ∧
      (offer = sender → Complete C hr b (toReceiver n sender offer extra) (arrival n sender extra)) ∧
      (offer = sender → extra = false → FarSignal152.Receipt C hr b
        ((toReceiver n sender offer extra).append Receiver153.listen)
        (Relay157.finish (arrival n sender extra))) := by
  obtain ⟨orig,n,opts⟩ := Gate157.named C hc hr b
  refine ⟨orig,n,fun sender offer extra => ?_⟩
  obtain ⟨base,_,test,afterGuard⟩ := opts sender offer
  have paid (matchOffer : offer = sender) :
      Complete C hr b (toReceiver n sender offer extra) (arrival n sender extra) :=
    Relay157.continued C hr b _ _ (afterGuard matchOffer extra)
  refine ⟨⟨?_,fun m => (paid m).2.1⟩,paid,?_⟩
  · rintro ⟨⟨last,run⟩,_⟩
    obtain ⟨_,prep,_⟩ := (executes_append step _ _ _ _).mp run
    obtain ⟨_,gated,_⟩ := (executes_append step _ _ _ _).mp prep
    obtain ⟨atMark,sourceRun,read⟩ := (executes_append step _ _ _ _).mp gated
    obtain rfl : atMark = delivered n sender := Trial150.sameEnd sourceRun base.1
    exact ((test _).mp read).1
  · intro m bright
    subst extra
    exact Relay157.register C hr b _ _ (paid m) (Relay157.homeFresh n sender).1
      (Relay157.ready n sender)

end Seeker.Offer157
