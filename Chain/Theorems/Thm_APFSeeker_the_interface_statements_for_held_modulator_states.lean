/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_the_interface_statements_for_held_modulator_states
title: Interface in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, Interface149.lean and its original source and build records.
statement: The checked rows exhaust the held original states, including their input.
-/
import Definitions.Def_APFSeeker_TheInterfaceForHeldModulatorStates

set_option autoImplicit false

namespace Seeker.Interface149

open LawsOfForm

/-- The checked rows exhaust the held original states, including their input. -/
theorem eightAll : ∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s ↔
    ∃ p : Phase, input p = a ∧ eight p = s := by decide +kernel

theorem eightTable : ∀ (a : Bool) (p : Phase),
    settle eightStep a 4 (eight p) = eight (command a p) := by decide +kernel

theorem eightHeld : ∀ p : Phase, eightStep (input p) (eight p) = eight p := by decide +kernel

theorem commandInput : ∀ (a : Bool) (p : Phase), input (command a p) = a := by decide +kernel

private theorem waitHeld {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (a : Bool) (s t : Fin n → Bool) (arrives : settle step a 4 s = t) (held : step a t = t) :
    ∀ extra : Nat, settle step a (4 + extra) s = t := by
  intro extra
  induction extra with
  | zero => exact arrives
  | succ extra ih => exact (congrArg (step a) ih).trans held

theorem tableLog {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (raw : Phase → Fin n → Bool) (read : (Fin n → Bool) → Bool × Bool)
    (table : ∀ a p, settle step a 4 (raw p) = raw (command a p))
    (held : ∀ p, step (input p) (raw p) = raw p) (w : List Command) (p : Phase) :
    log step read w (raw p) = phaseLog (fun q => read (raw q)) w p := by
  induction w generalizing p with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,extra⟩ := head
    have fix := held (command a p)
    rw [commandInput] at fix
    simp only [log,phaseLog,waitHeld step a _ _ (table a p) fix extra,ih]

end Seeker.Interface149
