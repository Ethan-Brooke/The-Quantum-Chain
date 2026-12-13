/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_the_history_statements_for_held_modulator_states
title: History in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, History149.lean and its original source and build records.
statement: No property of the entire family of settled output logs can classify S on both concrete devices, even when the initial phase and every external command are known.
-/
import Definitions.Def_APFSeeker_TheHistoryForHeldModulatorStates

set_option autoImplicit false

namespace Seeker.History149

open Interface149 LawsOfForm

theorem sameBits : ∀ p : Phase, bits (eight p) = sevenBits (ExactFour149.held p) := by decide +kernel

theorem sevenHeld : ∀ p : Phase, ExactFour149.step (input p) (ExactFour149.held p) = ExactFour149.held p := by
  intro p
  exact (ExactFour149.allHeld _ _).mpr ⟨p,rfl,rfl⟩

theorem sevenTable : ∀ (a : Bool) (p : Phase), settle ExactFour149.step a 4 (ExactFour149.held p) =
    ExactFour149.held (command a p) := by decide +kernel

/-- Arbitrary finite input schedules, with arbitrary extra waiting time per command;
the actual two bits match at every settled observation, including the initial one. -/
theorem sameHistory (w : List Command) (p : Phase) :
    log eightStep bits w (eight p) = log ExactFour149.step sevenBits w (ExactFour149.held p) := by
  rw [tableLog eightStep eight bits eightTable eightHeld,
    tableLog ExactFour149.step ExactFour149.held sevenBits sevenTable sevenHeld]
  exact congrArg (fun read => phaseLog read w p) (funext sameBits)

/-- Every held start of either device has a matching held start on the other at the
same input, valid simultaneously for every command word. -/
theorem allHistories :
    (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
      ∃ t : Fin 7 → Bool, ExactFour149.step a t = t ∧ ∀ w, log eightStep bits w s = log ExactFour149.step sevenBits w t) ∧
    (∀ (a : Bool) (t : Fin 7 → Bool), ExactFour149.step a t = t →
      ∃ s : Fin 8 → Bool, eightStep a s = s ∧ ∀ w, log eightStep bits w s = log ExactFour149.step sevenBits w t) := by
  constructor
  · intro a s hs
    obtain ⟨p,rfl,rfl⟩ := (eightAll a s).mp hs
    exact ⟨_,sevenHeld p,fun w => sameHistory w p⟩
  · intro a t ht
    obtain ⟨p,rfl,rfl⟩ := (ExactFour149.allHeld a t).mp ht
    exact ⟨_,eightHeld p,fun w => sameHistory w p⟩

/-- The chosen sign outputs transform under one knock by the chain's signed quarter turn. -/
theorem quarterTurn : ∀ p : Phase,
    let v := sevenBits (ExactFour149.held p)
    sevenBits (ExactFour149.held (p+1)) = (!v.2,v.1) := by decide +kernel

theorem eightWiring : HasWiringTurn eightStep := by
  refine ⟨APFSib.TwoModulators.halfTurnRenaming,?_,
    APFSib.TwoModulators.the_half_turn_renaming_keeps_E4s_wiring,
    APFSib.TwoModulators.two_knocks_from_a_held_state_of_E4_reach_it_renamed⟩
  intro i j eq
  simpa only [APFSib.TwoModulators.the_half_turn_renaming_is_its_own_undoing] using
    congrArg APFSib.TwoModulators.halfTurnRenaming eq

theorem sevenNoWiring : ¬ HasWiringTurn ExactFour149.step := by
  rintro ⟨r,inj,_,reflects⟩
  apply ExactFour149.noRename
  refine ⟨r,inj,?_⟩
  intro p
  have comm := reflects (input p) (ExactFour149.held p) (sevenHeld p)
  have real : ∀ p : Phase, settle ExactFour149.step (input p) 4
      (settle ExactFour149.step (!(input p)) 4 (ExactFour149.held p)) = ExactFour149.held (p+2) := by
    decide +kernel
  exact (real p).symm.trans comm

/-- No property of the entire family of settled output logs can classify S on both
concrete devices, even when the initial phase and every external command are known. -/
theorem noSettledCriterion :
    ¬ ∃ test : (Phase → List Command → List (Bool × Bool)) → Prop,
      ((test (fun p w => log eightStep bits w (eight p))) ↔ HasWiringTurn eightStep) ∧
      ((test (fun p w => log ExactFour149.step sevenBits w (ExactFour149.held p))) ↔
        HasWiringTurn ExactFour149.step) := by
  rintro ⟨test,eightTest,sevenTest⟩
  have tables : (fun p w => log eightStep bits w (eight p)) =
      (fun p w => log ExactFour149.step sevenBits w (ExactFour149.held p)) :=
    funext (fun p => funext (fun w => sameHistory w p))
  have yes := eightTest.mpr eightWiring
  rw [tables] at yes
  exact sevenNoWiring (sevenTest.mp yes)

end Seeker.History149
