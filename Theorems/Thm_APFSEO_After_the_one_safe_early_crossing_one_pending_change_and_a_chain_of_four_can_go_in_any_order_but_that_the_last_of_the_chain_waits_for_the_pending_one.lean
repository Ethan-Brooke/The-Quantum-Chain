/-
name: APFSEO_After_the_one_safe_early_crossing_one_pending_change_and_a_chain_of_four_can_go_in_any_order_but_that_the_last_of_the_chain_waits_for_the_pending_one
title: After the one safe early crossing one pending change and a chain of four can go in any order, but that the last of the chain waits for the pending one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. boundaries, state_coordinates: nine states, by how far the chain is and whether the pending change is done.
 2. exact_graph, untwin: what can follow what, and nothing else.
 3. commute_at_three: the pending change before or after the crossing.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheNineStatesByTheirPlaceInTheChainAndThePendingChange
import Theorems.Thm_APFSEO_A_second_crossing_leads_to_one_end_exactly_after_all_four_changes_or_after_three_from_two_of_the_four_starts_and_a_rule_said_alike_of_all_starts_must_wait_for_all_four
import Definitions.Def_APFSEO_TheExchangeOfTheEightGatesAsAList

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem boundaries : ∀ b : Bool, again (base b) 3 = (true,node b 0) ∧
    again (base b) 4 = (true,node b 3) ∧ knock (knock (base b)) = (true,node b 8) ∧
    node b 3 = fire (node b 0) (pending b) := by decide

theorem state_coordinates :
    (∀ i j : Fin 9, cleared i = cleared j → stage i = stage j → i = j) ∧
    (∀ b : Bool, ∀ i : Fin 9, ∀ j : Fin 8,
      (node b i j ≠ node b 0 j ↔
        (j = pending b ∧ cleared i = 1) ∨ ∃ k : Fin 4, k.val < stage i ∧ j = chain b k)) ∧
    (∀ b : Bool, ∀ i j : Fin 9, node b i = node b j → i = j) := by
  decide +kernel

theorem untwin {a : Bool} {x y : Gates} :
    TurnsSome a (swapG x) y ↔ TurnsSome a x (swapG y) := by
  constructor <;> intro h <;> simpa only [twice] using twin_move h

theorem exact_graph (b : Bool) (i : Fin 9) (y : Gates) :
    TurnsSome true (node b i) y ↔ ∃ j, edge i j ∧ y = node b j := by
  have tab : ∀ i j : Fin 9, TurnsSome true (SeedOfTime.g i) (SeedOfTime.g j) ↔ edge i j := by
    unfold TurnsSome edge
    decide +kernel
  cases b
  · constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := SeedOfTime.decrease i _ h
      exact ⟨j,(tab i j).mp h,rfl⟩
    · rintro ⟨j,e,rfl⟩
      exact (tab i j).mpr e
  · constructor
    · intro h
      have h' := (untwin (x := SeedOfTime.g i)).mp h
      obtain ⟨j,_,e⟩ := SeedOfTime.decrease i _ h'
      rw [e] at h'
      exact ⟨j,(tab i j).mp h',by change y = swapG (SeedOfTime.g j); simpa only [twice] using congrArg swapG e⟩
    · rintro ⟨j,e,rfl⟩
      exact twin_move ((tab i j).mpr e)

theorem commute_at_three (b : Bool) :
    let z := base b
    let i := pending b
    (pulse 4 z).2 = fire (pulse 3 z).2 i ∧
    TurnsSome (pulse 3 z).1 (pulse 3 z).2 (pulse 4 z).2 ∧
    (again z 4).2 = fire (again z 3).2 i ∧
    TurnsSome (again z 3).1 (again z 3).2 (again z 4).2 := by
  cases b <;> unfold TurnsSome <;> decide

end CausalOrder
