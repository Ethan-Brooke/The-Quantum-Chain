/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_the_the_original_eight_mark_half_turn_laws_statements_for_held_modulator_states
title: The original eight mark half turn laws in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, packet 424; original supplier of Seeker 149, as identified in SOURCE_CORRESPONDENCE.json.
statement: 4. The half turn: two knocks from a held state reach the held state renamed.
-/
import Definitions.Def_APFSib_TheRenamingOfE4sEightMarksThatExchangesItsTwoHalves
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace APFSib.TwoModulators

open LawsOfForm

/-- 1. The renaming is its own undoing. -/
theorem the_half_turn_renaming_is_its_own_undoing :
    ∀ i : Fin 8, halfTurnRenaming (halfTurnRenaming i) = i := by
  decide

/-- 2. It keeps E4's wiring. -/
theorem the_half_turn_renaming_keeps_E4s_wiring :
    ∀ (a : Bool) (s : Fin 8 → Bool),
      eightStep a (s ∘ halfTurnRenaming) = eightStep a s ∘ halfTurnRenaming := by
  decide +kernel

/-- 3. It takes held states to held states at the same input. -/
theorem the_half_turn_renaming_takes_held_states_to_held_states :
    ∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
      eightStep a (s ∘ halfTurnRenaming) = s ∘ halfTurnRenaming := by
  intro a s h
  rw [the_half_turn_renaming_keeps_E4s_wiring, h]

/-- 4. The half turn: two knocks from a held state reach the held state renamed. -/
theorem two_knocks_from_a_held_state_of_E4_reach_it_renamed :
    ∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
      settle eightStep a 4 (settle eightStep (!a) 4 s) = s ∘ halfTurnRenaming := by
  decide +kernel

end APFSib.TwoModulators
