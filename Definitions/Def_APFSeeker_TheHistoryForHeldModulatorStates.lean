/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_TheHistoryForHeldModulatorStates
title: History in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, History149.lean and its original source and build records.
statement: S as an injective renaming of internal marks that commutes with every update and realizes the two-knock state on all held starts at the original four-tick cadence.
-/
import Theorems.Thm_APFSeeker_the_interface_statements_for_held_modulator_states
import Theorems.Thm_APFSeeker_the_exact_four_statements_for_held_modulator_states
import Theorems.Thm_APFSeeker_the_latency_statements_for_held_modulator_states
import Theorems.Thm_APFSeeker_the_the_original_eight_mark_half_turn_laws_statements_for_held_modulator_states

set_option autoImplicit false

namespace Seeker.History149

open Interface149 LawsOfForm

def sevenBits (s : Fin 7 → Bool) : Bool × Bool := (s 3, s 0)

/-- S as an injective renaming of internal marks that commutes with every update and
realizes the two-knock state on all held starts at the original four-tick cadence. -/
def HasWiringTurn {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool) : Prop :=
  ∃ r : Fin n → Fin n, Function.Injective r ∧
    (∀ a s, step a (s ∘ r) = step a s ∘ r) ∧
    ∀ a s, step a s = s → settle step a 4 (settle step (!a) 4 s) = s ∘ r

end Seeker.History149
