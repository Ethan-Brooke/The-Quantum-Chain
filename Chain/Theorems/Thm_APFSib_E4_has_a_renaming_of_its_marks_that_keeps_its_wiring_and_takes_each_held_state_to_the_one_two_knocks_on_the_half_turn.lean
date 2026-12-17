/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_E4_has_a_renaming_of_its_marks_that_keeps_its_wiring_and_takes_each_held_state_to_the_one_two_knocks_on_the_half_turn
title: E4 has a renaming of its marks that keeps its wiring, and it takes each held state to the one two knocks on:
 the half turn is a symmetry of the drawing
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 17:11 Pacific, "Yes" (a direction; not a ruling). Used: the archive's
 eightStep and settle (Def_LawsOfForm_Modulator), and this packet's halfTurnRenaming.
status: PROVED (standard axioms). No definitions.
statement: in words.
 1. The renaming is its own undoing.
 2. It keeps E4's wiring: renaming the marks and then stepping is stepping and then renaming, at either input.
 3. So it takes held states to held states at the same input.
 4. The half turn: from a held state at input a, two knocks (the input crossed, four steps; crossed back, four
    steps) reach the held state renamed.
note: What it shows. The half turn (two knocks: both outputs turned over, row 353's order) is carried by the
 drawing itself, as the exchange of its two halves. This folder's search finds that this is what eight marks buy:
 with fewer than eight, no network of marks that hold, halve, are read by two marks in quarter turns and turn one
 mark at a time has such a renaming (with crosses of any size; by SAT, not typed), and of crosses over two things
 E4 is the only one of eight (by SAT, knocks of at most 16 steps; not typed). No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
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
