/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_the_exact_four_statements_for_held_modulator_states
title: Exact four in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, ExactFour149.lean and its original source and build records.
statement: Two steps from phase 1 go from two marked sites to three. Injective coordinate relabelling alone is already impossible, before asking about wires.
-/
import Definitions.Def_APFSeeker_TheExactFourForHeldModulatorStates

set_option autoImplicit false

namespace Seeker.ExactFour149

theorem allHeld : ∀ (a : Bool) (s : State), step a s = s ↔
    ∃ p : Fin 4, a = input p ∧ s = held p := by decide +kernel

theorem readPair : ∀ p q : Fin 4,
    (held p 3, held p 0) = (held q 3, held q 0) ↔ p = q := by decide +kernel

theorem oneOutputChanges : ∀ p : Fin 4,
    (held p 3 ≠ held (p+1) 3) ↔ (held p 0 = held (p+1) 0) := by decide +kernel

theorem bothOutputsReverse : ∀ p : Fin 4,
    held (p+2) 3 = !(held p 3) ∧ held (p+2) 0 = !(held p 0) := by decide +kernel

theorem knock (p : Fin 4) :
    LawsOfForm.settle step (!(input p)) 4 (held p) = held (p+1) := by
  revert p
  decide +kernel

/-- Before settling on each of the four knocks there is at most one enabled
mark at every primitive update. The fourth endpoint is already held. -/
theorem oneMarkAtATime : ∀ (p t : Fin 4) (i j : Fin 7),
    let a := !(input p)
    let s := LawsOfForm.settle step a t.val (held p)
    step a s i ≠ s i → step a s j ≠ s j → i = j := by decide +kernel

theorem stableAtEnd : ∀ p : Fin 4, step (!(input p)) (held (p+1)) = held (p+1) := by
  decide +kernel

private theorem phaseOneSupport : ∀ i : Fin 7, held 1 i = true ↔ i = 0 ∨ i = 3 := by
  decide +kernel

/-- Two steps from phase 1 go from two marked sites to three. Injective
coordinate relabelling alone is already impossible, before asking about wires. -/
theorem noRename : ¬ ∃ r : Fin 7 → Fin 7, Function.Injective r ∧
    ∀ p : Fin 4, held (p+2) = held p ∘ r := by
  rintro ⟨r,inj,turn⟩
  have target (j : Fin 7) (on : held 3 j = true) : r j = 0 ∨ r j = 3 := by
    have eq := congrFun (turn 1) j
    change held 3 j = held 1 (r j) at eq
    exact (phaseOneSupport (r j)).mp (eq.symm.trans on)
  have one := target 1 (by decide)
  have four := target 4 (by decide)
  have six := target 6 (by decide)
  have sep14 : r 1 ≠ r 4 := fun e => (by decide : (1 : Fin 7) ≠ 4) (inj e)
  have sep16 : r 1 ≠ r 6 := fun e => (by decide : (1 : Fin 7) ≠ 6) (inj e)
  have sep46 : r 4 ≠ r 6 := fun e => (by decide : (4 : Fin 7) ≠ 6) (inj e)
  rcases one with one | one <;> rcases four with four | four <;> rcases six with six | six <;> simp_all

end Seeker.ExactFour149
