/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_shared_suffix_statements_for_held_ring_and_original_service
title: Shared suffix in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, SharedSuffix138.lean and its original source and build records.
statement: Both branches execute from their own cut. Each entire history carries its own exact prefix-union bill. No constraint on the two final memories or tasks after an arbitrary suffix.
-/
import Definitions.Def_APFSeeker_TheSharedSuffixForHeldRingAndOriginalService

set_option autoImplicit false

open APFPaper1.Continuation APFOne

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Dispatch (keys)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 (after wholeWord)

open Seeker.HeldGrid138 (OriginalRun ringValue)

namespace Seeker.SharedSuffix138

private theorem continuePaid (C : NNReal) {x s : Seeker.Dispatch.Room} {t : Ctx}
    (p : Word Fr gTwo gTwo) (u : Word Fr gTwo t) {y : St t}
    (pre : Executes step p x s) (tail : Executes step u s y) (paid : charge p = keys) :
    Executes step (p.append u) x y ∧ charge (p.append u) = keys ∪ charge u ∧
    (InClass C gTwo x ⟨t, p.append u⟩ ↔ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  have run := (executes_append step p u x y).mpr ⟨s, pre, tail⟩
  have amount := (charge_append p u).trans (congrArg (fun a => a ∪ charge u) paid)
  refine ⟨run, amount, ?_⟩
  change ((∃ v, Executes step (p.append u) x v) ∧ calibration gTwo (charge (p.append u)) ≤ _)
    ↔ _
  rw [amount]
  exact ⟨And.right, fun fits => ⟨⟨y, run⟩, fits⟩⟩

theorem barePrefix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    Executes step serveThenSettle89 (start site b named83) (afterService89 named83) ∧
    charge serveThenSettle89 = keys ∧
    (∀ ε : NNReal, bill86 ε serveThenSettle89 = 3 * ε) := by
  have d := (Domain089.namedFirst89 C hc hr b).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨d.1, d.2.2.1, d.2.2.2.1⟩

theorem knockedPrefix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    Executes step (wholeWord k) (start site b named83) (after k (afterService89 named83)) ∧
    charge (wholeWord k) = keys := by
  have d := (Knock132.named C hc hr b k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨d.1, d.2.2.2.2.1⟩

theorem paidBare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    {t : Ctx} (u : Word Fr gTwo t) {y : St t} (run : Executes step u (afterService89 named83) y) :
    Paid C (start site b named83) serveThenSettle89 u y := by
  have p := barePrefix C hc hr b
  exact continuePaid C (x := start site b named83) (s := afterService89 named83)
    serveThenSettle89 u (y := y) p.1 run p.2.1

theorem paidKnocked (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    {t : Ctx} (u : Word Fr gTwo t) {y : St t}
    (run : Executes step u (after k (afterService89 named83)) y) :
    Paid C (start site b named83) (wholeWord k) u y := by
  have q := knockedPrefix C hc hr b k
  exact continuePaid C (x := start site b named83) (s := after k (afterService89 named83))
    (wholeWord k) u (y := y) q.1 run q.2

theorem sameReadings (s : Seeker.Dispatch.Room) (k : Fin 2) {t : Ctx}
    (u : Word Fr gTwo t) {y₀ y₁ : St t}
    (bare : Executes step u s y₀) (knocked : Executes step u (after k s) y₁) :
    y₀.1 = y₁.1 ∧ (∀ d : APFPaper6.TiedGrid.St → ℂ, d y₀.1 = d y₁.1) := by
  have g := WordGrid138.sameGrid u (x := s) (y := after k s) (z := y₀) (v := y₁)
    rfl bare knocked
  exact ⟨g, fun d => congrArg d g⟩

/-- Both branches execute from their own cut. Each entire history carries its own exact
prefix-union bill. No constraint on the two final memories or tasks after an arbitrary suffix. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    {t : Ctx} (u : Word Fr gTwo t) {y₀ y₁ : St t}
    (bare : Executes step u (afterService89 named83) y₀)
    (knocked : Executes step u (after k (afterService89 named83)) y₁) :
    OriginalRun C hr b k ∧
    Paid C (start site b named83) serveThenSettle89 u y₀ ∧
    Paid C (start site b named83) (wholeWord k) u y₁ ∧
    y₀.1 = y₁.1 ∧ (∀ d : APFPaper6.TiedGrid.St → ℂ, d y₀.1 = d y₁.1) := by
  exact ⟨(HeldGrid138.named C hc hr b k).1, paidBare C hc hr b u bare,
    paidKnocked C hc hr b k u knocked, sameReadings (afterService89 named83) k u bare knocked⟩

end Seeker.SharedSuffix138
