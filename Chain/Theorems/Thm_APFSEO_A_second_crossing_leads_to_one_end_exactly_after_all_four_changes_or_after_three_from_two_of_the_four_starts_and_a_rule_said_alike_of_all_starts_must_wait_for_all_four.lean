/-
name: APFSEO_A_second_crossing_leads_to_one_end_exactly_after_all_four_changes_or_after_three_from_two_of_the_four_starts_and_a_rule_said_alike_of_all_starts_must_wait_for_all_four
title: A second crossing leads to one end exactly after all four changes, or after three from two of the four starts, and a rule said alike of all starts must wait for all four
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. classify, flip_done, overlap, third: the whole list.
 2. uniform, common_policy: one rule for every start.
 3. permutes, twice, twin_move, twin_return: the ring's own symmetry.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheExchangeOfTheEightGatesAsAList
import Theorems.Thm_APFSEO_Crossed_back_after_one_or_two_changes_or_after_three_from_two_of_the_four_starts_a_ring_can_end_in_either_of_two_settled_states_by_the_order_in_which_its_gates_go
import Definitions.Def_APFSEO_ASecondCrossingAfterSomeChangesAndTheRunsThatCanFollowIt

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem flip_done (z : St) (hz : held z) : Settles (again z 4) := by
  let x := knock z
  have hx : held x := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1
  change Settles (pulse 0 x)
  refine ⟨before_rest x hx 0 (by decide),4,(knock x).2,?_⟩
  rintro n _ ⟨r,h,m,rfl⟩
  have a : eightStep (!(!x.1)) x.2 = x.2 := by rw [Bool.not_not]; exact hx
  obtain ⟨b,e⟩ :=
    every_run_in_any_order_from_a_settled_state_with_the_input_crossed_is_the_steps_own_run_of_at_most_four_moves
      (!x.1) x.2 a r n h m
  refine ⟨b,fun rest => ?_⟩
  rw [e n le_rfl] at rest ⊢
  have eq : n = 4 := by
    by_contra ne
    exact before_rest x hx n (by omega) rest
  subst n
  rfl

theorem permutes (x : Gates) (j : Fin 8) : swapG x j = x (perm j) := by
  fin_cases j <;> rfl

theorem twice (x : Gates) : swapG (swapG x) = x := by
  funext j
  fin_cases j <;> rfl

theorem twin_move {a : Bool} {x y : Gates} (h : TurnsSome a x y) :
    TurnsSome a (swapG x) (swapG y) := by
  refine ⟨fun e => h.1 (by simpa only [twice] using congrArg swapG e),fun j => ?_⟩
  rw [gate_symmetry,permutes,permutes,permutes]
  exact h.2 _

theorem twin_return (z : St) (h : Settles z) : Settles (twin z) := by
  obtain ⟨nh,n,v,b⟩ := h
  refine ⟨?_,n,swapG v,?_⟩
  · intro a
    change eightStep z.1 (swapG z.2) = swapG z.2 at a
    rw [gate_symmetry] at a
    apply nh
    change eightStep z.1 z.2 = z.2
    simpa only [twice] using congrArg swapG a
  · rintro k _ ⟨r,e,m,rfl⟩
    have base : Path z k (swapG (r k)) :=
      ⟨fun i => swapG (r i),by change swapG (r 0) = _; rw [e]; exact twice _,fun j hj => twin_move (m j hj),rfl⟩
    obtain ⟨le,endAt⟩ := b _ _ base
    refine ⟨le,fun eq => ?_⟩
    have p := endAt ((gate_symmetry _ _).trans (congrArg swapG eq))
    simpa only [twice] using congrArg swapG p

theorem overlap : Settles (again z0 3) := by
  change Settles SeedOfTime.early
  refine ⟨SeedOfTime.start_and_end.2.2.1,5,z2.2,?_⟩
  rintro n _ ⟨r,a,m,rfl⟩
  obtain ⟨le,e⟩ := SeedOfTime.all_orders r n a m
  refine ⟨le,fun h => e ?_⟩
  intro v u
  exact u.1 (funext fun i => (u.2 i).elim id (fun w => w.trans (congrFun h i)))

theorem third (z : St) (hz : held z) (a : z.1 = true) : Settles (again z 3) := by
  rcases four z hz with rfl|rfl|rfl|rfl
  · exact overlap
  · contradiction
  · rw [show again z2 3 = twin (again z0 3) by decide]
    exact twin_return _ overlap
  · contradiction

/-- Complete classification for one re-crossing, after 0 to 4 effective
    changes of the first response, followed by a fixed input. -/
theorem classify (z : St) (hz : held z) (k : ℕ) (hk : k ≤ 4) :
    Settles (again z k) ↔ k = 4 ∨ (k = 3 ∧ z.1 = true) := by
  constructor
  · intro h
    by_contra ne
    have pos : k ≠ 0 := by
      rintro rfl
      apply h.1
      change eightStep (!(!z.1)) z.2 = z.2
      rw [Bool.not_not]; exact hz
    apply fork_excludes z hz k _ h
    apply all_forks z hz k
    cases a : z.1 <;> simp [a] at ne ⊢ <;> omega
  · rintro (rfl|⟨rfl,a⟩)
    · exact flip_done _ hz
    · exact third _ hz a

/-- A common cut tested on all input phases. No target final state is assumed. -/
theorem uniform (k : ℕ) (hk : k ≤ 4) :
    (∀ z, held z → Settles (again z k)) ↔ k = 4 := by
  constructor
  · intro h
    have p := (classify z1 (by decide) _ hk).mp (h _ (by decide))
    exact p.resolve_right fun a => absurd a.2 (by decide)
  · rintro rfl z hz
    exact flip_done z hz

/-- For four possible starts a release policy invariant under the native
    quarter turn must wait if every release is safe. -/
theorem common_policy (may : St → ℕ → Prop)
    (invariant : ∀ z, held z → ∀ k, may z k → may (knock z) k)
    (safe : ∀ z, held z → ∀ k, may z k → Settles (again z k))
    (z : St) (hz : held z) (k : ℕ) (hk : k ≤ 4) (release : may z k) : k = 4 := by
  have hn := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1
  have a := (classify z hz k hk).mp (safe _ hz _ release)
  have b := (classify (knock z) hn k hk).mp (safe _ hn _ (invariant z hz k release))
  rcases a with eq|⟨_,v⟩
  · exact eq
  · exact b.resolve_right fun h => by
      have u : (!z.1) = true := h.2
      rw [v] at u
      contradiction

end CausalOrder
