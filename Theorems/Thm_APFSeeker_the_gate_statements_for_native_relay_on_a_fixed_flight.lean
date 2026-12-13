/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_the_gate_statements_for_native_relay_on_a_fixed_flight
title: Gate in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Gate157.lean and its original source and build records.
statement: One source preparation works for both source settings. The offer is a physical positive test. Its success restores the complete room. The three upstream ticks are independently chosen and incur no new key.
-/
import Definitions.Def_APFSeeker_TheGateForNativeRelayOnAFixedFlight

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (Complete LocalWord launch)

open Seeker.Signal152 (loaded delivered)

namespace Seeker.Gate157

theorem table (sender offer : Bool) :
    Interface149.eight (Signal152.phase sender) (port offer) = true ↔ offer = sender := by
  cases sender <;> cases offer <;> decide

theorem afterTest (C : NNReal) (hr : Respects C) (b extra : Bool) (w : LocalWord) (s : Room)
    (old : Complete C hr b w s) : Complete C hr b (w.append (prepWord extra)) (prepRoom extra s) := by
  cases extra with
  | false => exact Trial152.appendPaid C hr b _ _ _ _ old rfl (Finset.empty_subset _) old.2.2.1
  | true =>
    apply Trial152.appendPaid C hr b _ _ _ _ old (FieldLap130.run true _)
    · rw [FieldLap130.cost]
      exact Finset.empty_subset _
    · exact FieldLap130.task C hr true _ old.2.2.1

/-- One source preparation works for both source settings. The offer is a physical
positive test. Its success restores the complete room. The three upstream ticks
are independently chosen and incur no new key. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4, ∀ sender offer : Bool,
      Complete C hr b (loaded n sender) (delivered n sender) ∧
      (InClass C gTwo (launch b) ⟨gTwo,gated n sender offer⟩ ↔ offer = sender) ∧
      (∀ s, Executes step (Signal152.target (port offer)) (delivered n sender) s ↔
        offer = sender ∧ s = delivered n sender) ∧
      (offer = sender → ∀ extra, Complete C hr b (setup n sender offer extra)
        (prepRoom extra (delivered n sender))) := by
  obtain ⟨orig,n,_,_,choices⟩ := Signal152.named C hc hr b
  refine ⟨orig,n,fun sender offer => ?_⟩
  obtain ⟨_,base,bits,tests⟩ := choices sender
  obtain ⟨ad,paid,_⟩ := tests (port offer)
  refine ⟨base,ad.trans (table sender offer),?_,?_⟩
  · intro s
    change Executes step (Tap150.test _) (delivered n sender) s ↔ _
    rw [Tap150.runIff,bits,table]
  · intro matched extra
    exact afterTest C hr b extra _ _ (paid ((table _ _).2 matched))

end Seeker.Gate157
