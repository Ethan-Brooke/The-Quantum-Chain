/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_the_latency_statements_for_held_modulator_states
title: Latency in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, Latency149.lean and its original source and build records.
statement: In particular, this rules out the two-input injective intertwiner.
-/
import Theorems.Thm_APFSeeker_the_exact_four_statements_for_held_modulator_states

set_option autoImplicit false

namespace Seeker.Latency149

open LawsOfForm

variable {n : Nat}

variable {step : Bool → (Fin n → Bool) → Fin n → Bool}

variable {lift : (Fin n → Bool) → Fin n → Bool}

/-- A map that commutes with the update at the chosen input commutes with
every finite settling run at that input. -/
theorem settleMapAt (a : Bool) (comm : ∀ s, step a (lift s) = lift (step a s))
    (s : Fin n → Bool) (t : Nat) :
    settle step a t (lift s) = lift (settle step a t s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step a (settle step a t (lift s)) = lift (step a (settle step a t s))
    rw [ih, comm]

theorem settleMap (comm : ∀ a s, step a (lift s) = lift (step a s))
    (a : Bool) (s : Fin n → Bool) (t : Nat) :
    settle step a t (lift s) = lift (settle step a t s) :=
  settleMapAt a (comm a) s t

/-- An injective lift preserves the first instant of stability, even if it can
recode the whole state in a way more general than permuting its marks. -/
theorem stableAtIff (comm : ∀ a s, step a (lift s) = lift (step a s))
    (inj : Function.Injective lift) (a : Bool) (s : Fin n → Bool) (t : Nat) :
    step a (settle step a t (lift s)) = settle step a t (lift s) ↔
    step a (settle step a t s) = settle step a t s := by
  rw [settleMap comm, comm]
  exact ⟨fun h => inj h, fun h => congrArg lift h⟩

/-- At input one, the knock from phase zero is stable after three changes.
The same test from phase two still sees an enabled internal change. -/
theorem oppositeLatency :
    let a := settle ExactFour149.step true 3 (ExactFour149.held 0)
    let b := settle ExactFour149.step true 3 (ExactFour149.held 2)
    ExactFour149.step true a = a ∧ ExactFour149.step true b ≠ b := by
  decide +kernel

/-- Once the source is stable, its image under any commuting state map must
already be stable. This one fixed-input control excludes even a noninjective map. -/
theorem noLiftAtOne :
    ¬ ∃ f : ExactFour149.State → ExactFour149.State,
      (∀ s, ExactFour149.step true (f s) = f (ExactFour149.step true s)) ∧
      f (ExactFour149.held 0) = ExactFour149.held 2 := by
  rintro ⟨f, comm, half⟩
  apply oppositeLatency.2
  rw [← half, settleMapAt true comm, comm, oppositeLatency.1]

/-- In particular, this rules out the two-input injective intertwiner. -/
theorem noInjectiveLift :
    ¬ ∃ f : ExactFour149.State → ExactFour149.State,
      Function.Injective f ∧
      (∀ a s, ExactFour149.step a (f s) = f (ExactFour149.step a s)) ∧
      f (ExactFour149.held 0) = ExactFour149.held 2 := by
  rintro ⟨f, _, comm, half⟩
  exact noLiftAtOne ⟨f, comm true, half⟩

end Seeker.Latency149
