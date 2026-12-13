/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheSerialForSignedReceiverTests
title: Serial in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Serial161.lean and its original source and build records.
statement: Original service, acquired prefix, offered response and complete resource union. The witness is a single execution from the original launch room.
-/
import Theorems.Thm_APFSeeker_the_calibration_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_clock_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_ledger_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Serial161

open APFPaper1.Continuation APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFPaper6.TwoWaysGrid (openFirstAt madeFirstF)

open APFOne.OccupiedFlight (charge)

open Seeker.Trial142 (served)

open Seeker.TrialField140 (liftRoom)

open Seeker.Patterns139 (links)

open Seeker.Ledger161 (paid port whole)

open Seeker.Word161 (key active terminal)

noncomputable abbrev base (A : ℤ → ℤ → ZMod 4) (k : Fin 2) := liftRoom (links A) (served k)

noncomputable abbrev cut (A : ℤ → ℤ → ZMod 4) (k : Fin 2) := Ledger160.sample .across (base A k)

noncomputable abbrev between (A : ℤ → ℤ → ZMod 4) (k : Fin 2) := Ledger160.finish .across (base A k)

/-- Original service, acquired prefix, offered response and complete resource
union. The witness is a single execution from the original launch room. -/
def Record (C : NNReal) (hr : Respects C) (A : ℤ → ℤ → ZMod 4) (b : Bool) (k : Fin 2)
    (n : Nat) (p : V3) (answer : Prop) : Prop :=
  let x := Observation160.launch A b
  let y := between A k
  let z := terminal n p false y
  HeldGrid138.OriginalRun C hr b k ∧
  Executes stepQO (Knock132.wholeWord k) x (base A k) ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
  Executes stepQO (Word160.full .across k) x y ∧
  (InClassQO C gTwo x ⟨gTwo,Word160.full .across k⟩ ↔ 7 ≤ cap C gTwo) ∧
  (∀ t, Executes stepQO (whole k n p false) x t ↔ answer ∧ t = z) ∧
  charge (whole k n p false) = paid n p false ∧
  (∀ ε : NNReal, Price086.bill86 ε (whole k n p false) = 8 * ε) ∧
  (InClassQO C gTwo x ⟨gTwo,whole k n p false⟩ ↔ answer ∧ 8 ≤ cap C gTwo) ∧
  (answer → Return.satisfies C hr (z.1.1,z.2) ∧
    z.1.1.1 Receiver148.detectorKey = true ∧ z.1.1.1 (Word160.detectorKey .across) = true ∧
    z.1.1.1 (key n p false) = true ∧
    ∀ {j : Ctx} (u : Word Fr gTwo j), InClassQO C gTwo x ⟨j,(whole k n p false).append u⟩ ↔
      (∃ t, Executes stepQO u z t) ∧ calibration gTwo (paid n p false ∪ charge u) ≤ cap C gTwo)

end Seeker.Serial161
