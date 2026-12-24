/-
name: APFSEO_Crossed_back_after_three_of_its_four_changes_a_ring_has_two_orders_open_and_yet_one_end_since_every_run_of_changes_from_there_stops_at_one_settled_state_in_at_most_five
title: Crossed back after three of its four changes a ring has two orders open and yet one end, since every run of changes from there stops at one settled state in at most five
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "The seed of time" (Closet apf-seo/seed-of-time-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. same_moves, use_453: the moves are those of row 453, and from a settled start one gate at a time is open.
 2. start_and_end, two_next, not_unique: two gates are open at once.
 3. decrease, stop, all_orders: no order runs on, and all stop at one state.
note: From one start, where the outputs are both unmarked. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheNineStatesThatCanFollowAnEarlyCrossingAndHowManyChangesAreLeft
import Theorems.Thm_APFSEO_If_at_most_one_gate_is_unstable_crossing_the_input_opens_one_single_response_exactly_when_the_ring_is_settled_and_a_ring_that_crosses_only_then_takes_a_knock_in_five_steps
import Definitions.Def_APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens

set_option autoImplicit false

namespace SeedOfTime

open LawsOfForm OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (held St)

open APFSib.E4AsWritten (TurnsSome)

open APFSib.OrderWithNoClock

/-- These are exactly the same nontrivial moves. -/
theorem same_moves (z : St) (y : Gates) :
    change z y ↔ TurnsSome z.1 z.2 y := and_comm

/-- Recover our earlier single enabled marker statement directly from Sib's row 453. -/
theorem use_453 (z : St) (hz : held z) (k : Fin 4) : single (pulse k.val z) := by
  have e : eightStep (!(!z.1)) z.2 = z.2 := by rw [Bool.not_not]; exact hz
  obtain ⟨m,_,p⟩ := in_a_knock_four_different_markers_turn_each_unsettled_only_at_its_own_stage
    (!z.1) z.2 e
  exact ⟨m k,p k⟩

theorem start_and_end : early = (true,g 0) ∧ z2 = (true,g 8) ∧
    ¬ held early ∧ held z2 := by decide

theorem two_next : TurnsSome true early.2 (g 2) ∧ TurnsSome true early.2 (g 3) ∧
    (∀ i, (g 2 i ≠ early.2 i ↔ i = 0)) ∧ (∀ i, (g 3 i ≠ early.2 i ↔ i = 5)) := by
  unfold TurnsSome
  decide

theorem not_unique : ¬ uniqueResponse early := by
  rintro ⟨y,_,p⟩
  have a := p (g 2) ((same_moves early _).mpr two_next.1)
  have b := p (g 3) ((same_moves early _).mpr two_next.2.1)
  exact (by decide : g 2 ≠ g 3) (a.trans b.symm)

theorem decrease (i : Fin 9) (u : Gates) (m : TurnsSome true (g i) u) :
    ∃ j, left j < left i ∧ u = g j := by
  have tab : ∀ i : Fin 9, ∀ a b c d e f h k : Bool,
      TurnsSome true (g i) ![a,b,c,d,e,f,h,k] →
      ∃ j, left j < left i ∧ ![a,b,c,d,e,f,h,k] = g j := by
    unfold TurnsSome
    decide +kernel
  have eq : u = ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7] := by
    funext k
    fin_cases k <;> rfl
  rw [eq] at m ⊢
  exact tab i _ _ _ _ _ _ _ _ m

theorem stop (i : Fin 9) (endAt : ∀ v, ¬ TurnsSome true (g i) v) : g i = z2.2 := by
  have e : eightStep true (g i) = g i := by
    by_contra h
    exact endAt _ ⟨h,fun _ => Or.inr rfl⟩
  have t : ∀ i : Fin 9, eightStep true (g i) = g i → g i = z2.2 := by decide
  exact t i e

/-- Every maximal sequence of effective moves ends at outputs 11.
    Its order need not be unique. The bound excludes an infinite run. -/
theorem all_orders (r : ℕ → Gates) (n : ℕ) (s : r 0 = early.2)
    (moves : ∀ k, k < n → TurnsSome true (r k) (r (k+1))) :
    n ≤ 5 ∧ ((∀ v, ¬ TurnsSome true (r n) v) → r n = z2.2) := by
  have trace : ∃ i, r n = g i ∧ n + left i ≤ 5 := by
    induction n with
    | zero => exact ⟨0,s.trans (congrArg Prod.snd start_and_end.1),by decide⟩
    | succ k ih =>
      obtain ⟨i,eq,h⟩ := ih (fun j hj => moves j (by omega))
      have a := moves k (by omega)
      rw [eq] at a
      obtain ⟨j,lt,p⟩ := decrease i _ a
      exact ⟨j,p,by omega⟩
  obtain ⟨i,eq,h⟩ := trace
  rw [eq]
  exact ⟨by omega,stop i⟩

end SeedOfTime
