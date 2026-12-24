/-
name: APFSEO_From_a_settled_ring_one_crossing_of_the_input_wakes_one_gate_at_a_time_so_with_any_delays_and_any_gates_tried_the_settled_end_comes_after_four_changes_and_is_the_knock
title: From a settled ring one crossing of the input wakes one gate at a time, so with any delays and any gates tried the settled end comes after four changes and is the knock
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. one_enabled, forced_update, before_rest: at each of the four stages exactly one gate can change.
 2. schedule: every run, with waits left out, is the one run.
 3. complete, quiet: settled again exactly after four, and the end is the knock.
note: The input is crossed once and left. A run that stalls need not end. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_RunsOfTheEightGatesInWhichAnyGatesMayRespondAndWaitsAreFree

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

/-- Exactly one gate is unstable at each intermediate state, in all four cases. -/
theorem one_enabled (z : St) (hz : held z) (k : ℕ) (hk : k < 4) :
    ∃ i, sole (!z.1) (settle eightStep (!z.1) k z.2) i := by
  obtain ⟨a, s⟩ := z
  have hs : eightStep a s = s := hz
  rcases SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl) <;> decide

theorem forced_update {a : Bool} {x y : Gates} {i : Fin 8} (h : sole a x i)
    (u : LocalUpdate a x y) (m : y ≠ x) : y = eightStep a x := by
  have same (j : Fin 8) (ne : j ≠ i) : eightStep a x j = x j := by
    by_contra e
    exact ne ((h j).mp e)
  have rest (j : Fin 8) (ne : j ≠ i) : y j = x j :=
    (u j).elim id (fun b => b.trans (same j ne))
  funext j
  by_cases e : j = i
  · subst j
    rcases u i with b | b
    · exact (m (funext fun j => if ej : j = i then ej.symm ▸ b else rest j ej)).elim
    · exact b
  · exact (rest j e).trans (same j e).symm

theorem quiet {a : Bool} {x y : Gates} (e : eightStep a x = x)
    (u : LocalUpdate a x y) : y = x := by
  funext j
  exact (u j).elim id (fun b => b.trans (congrFun e j))

theorem before_rest (z : St) (hz : held z) (k : ℕ) (hk : k < 4) :
    eightStep (!z.1) (settle eightStep (!z.1) k z.2) ≠ settle eightStep (!z.1) k z.2 := by
  obtain ⟨i,h⟩ := one_enabled z hz k hk
  exact fun e => (h i).mpr rfl (congrFun e i)

/-- The complete trace after deleting repetitions, in units of effective updates. -/
theorem schedule (z : St) (hz : held z) (k : ℕ) (y : Gates) :
    Run (!z.1) z.2 k y ↔ k ≤ 4 ∧ y = settle eightStep (!z.1) k z.2 := by
  constructor
  · intro r
    induction r with
    | start => exact ⟨by decide,rfl⟩
    | delay _ ih => exact ih
    | @move n x u _ upd diff ih =>
      obtain ⟨le,rfl⟩ := ih
      have lt : n < 4 := by
        by_contra no
        have eq : n = 4 := by omega
        subst n
        exact diff (quiet (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1 upd)
      obtain ⟨i,h⟩ := one_enabled z hz n lt
      exact ⟨lt,forced_update h upd diff⟩
  · rintro ⟨le,rfl⟩
    induction k with
    | zero => exact .start
    | succ n ih => exact .move (ih (by omega)) (fun _ => Or.inr rfl) (before_rest z hz n le)

/-- The completed single crossing is exactly the native knock. -/
theorem complete (z : St) (hz : held z) (k : ℕ) (y : Gates) :
    Run (!z.1) z.2 k y ∧ eightStep (!z.1) y = y ↔ k = 4 ∧ ((!z.1),y) = knock z := by
  rw [schedule z hz]
  constructor
  · rintro ⟨⟨le,rfl⟩,stable⟩
    have e : k = 4 := by
      by_contra ne
      exact before_rest z hz k (by omega) stable
    subst k
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,h⟩
    have e : y = settle eightStep (!z.1) 4 z.2 := congrArg Prod.snd h
    subst y
    exact ⟨⟨by decide,rfl⟩,(a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1⟩

end OwnMotion
