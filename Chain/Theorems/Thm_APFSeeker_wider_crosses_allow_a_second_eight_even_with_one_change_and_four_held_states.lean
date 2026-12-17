/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_wider_crosses_allow_a_second_eight_even_with_one_change_and_four_held_states
title: Eight marks can copy every step of each settled E4 knock with a different drawing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's exact A, B, Q, C, S and relabelling definitions, the fixed-pair criterion and the four held starts of E4.
statement: With at most three things per cross, a second eight meets all five tests, has exactly the same four held pairs, and agrees with E4 throughout each knock. No renaming gives E4. A separate unheld control and an early reversal from a held start distinguish the drawings. No physical intervention is asserted.
-/
import Definitions.Def_APFSeeker_TheWiderCrossesOnEightMarks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Seeker.Wide184
open APFSib.EightMarks

theorem fixed (c : Fin 4) : step wide (inputAt c) (held c) = held c := by
  fin_cases c <;> decide +kernel

theorem four (c : Fin 4) : run wide (inputAt (c + 1)) (held c) 4 = held (c + 1) := by
  fin_cases c <;> decide +kernel

theorem runSucc (w : Net 8) (a : Bool) (z : Fin 8 → Bool) (t : ℕ) :
    run w a z (t + 1) = step w a (run w a z t) :=
  Function.iterate_succ_apply' _ _ _

theorem stable (c : Fin 4) (t : ℕ) (ht : 4 ≤ t) :
    run wide (inputAt (c + 1)) (held c) t = held (c + 1) := by
  induction t, ht using Nat.le_induction with
  | base => exact four c
  | succ t _ ih =>
    rw [runSucc, ih, fixed]

theorem one : OneAtATime wide held := by
  intro c t
  rcases Nat.lt_or_ge t 4 with ht | ht
  · interval_cases t <;> fin_cases c <;> decide +kernel
  · rw [stable c (t + 1) (by omega), stable c t ht]
    simp

theorem half : HalfTurn wide held := by
  refine ⟨⟨![4, 5, 3, 2, 0, 1, 7, 6], ![4, 5, 3, 2, 0, 1, 7, 6], by decide, by decide⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro c i
    fin_cases c <;> fin_cases i <;> rfl

theorem tests : Halves wide held ∧ ReadByTwo held 3 7 ∧ QuarterTurns held 3 7 ∧
    OneAtATime wide held ∧ HalfTurn wide held := by
  refine ⟨⟨fixed, fun c => ⟨4, four c⟩, 3, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ?_, one, half⟩
  unfold QuarterTurns
  decide

theorem meets : MeetsAll wide := ⟨held, 3, 7, tests⟩

theorem exactlyFour : ∀ (a : Bool) (z : Fin 8 → Bool), step wide a z = z →
    ∃ c : Fin 4, a = inputAt c ∧ z = held c := by
  decide +kernel

theorem sameFixed : ∀ (a : Bool) (z : Fin 8 → Bool),
    step wide a z = z ↔ step e4Net a z = z := by
  decide +kernel

theorem sameRun (c : Fin 4) (t : ℕ) :
    run wide (inputAt (c + 1)) (held c) t = run e4Net (inputAt (c + 1)) (held c) t := by
  rcases Nat.lt_or_ge t 4 with ht | ht
  · interval_cases t <;> fin_cases c <;> decide +kernel
  · rw [stable c t ht]
    induction t, ht using Nat.le_induction with
    | base => fin_cases c <;> decide +kernel
    | succ t _ ih =>
      rw [runSucc, ← ih]
      exact ((sameFixed _ _).mp (fixed _)).symm

theorem width : (∀ i, (wide i).card ≤ 3) ∧ (wide 0).card = 3 := by decide

theorem notE4 : ¬ ∃ τ : Equiv.Perm (Fin 8), relabelNet τ wide = e4Net := by
  rintro ⟨τ, h⟩
  have two : ∀ i, (e4Net i).card = 2 := by decide
  have atZero := two (τ 0)
  rw [← h, relabelNet, Finset.card_map, τ.symm_apply_apply, width.2] at atZero
  contradiction

theorem offHeld :
    let z : Fin 8 → Bool := fun i => decide (i = 1)
    step wide false z ≠ z ∧ step wide false z 0 = false ∧ step e4Net false z 0 = true := by
  decide +kernel

/-- Start at held zero, knock for just one step and reverse before settling.
    Mark 0 first differs, and mark 3, one of the two reading marks, later differs. -/
theorem interrupted :
    let z := step wide true (held 0)
    z = step e4Net true (held 0) ∧ step wide true z ≠ z ∧
    step wide false z 0 = true ∧ step e4Net false z 0 = false ∧
    run wide false z 3 3 = true ∧ run e4Net false z 3 3 = false := by
  decide +kernel

end Seeker.Wide184
