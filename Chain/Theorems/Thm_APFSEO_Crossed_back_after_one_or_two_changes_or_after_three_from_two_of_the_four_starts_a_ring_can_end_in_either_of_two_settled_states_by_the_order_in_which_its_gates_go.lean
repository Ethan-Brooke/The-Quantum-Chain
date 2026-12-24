/-
name: APFSEO_Crossed_back_after_one_or_two_changes_or_after_three_from_two_of_the_four_starts_a_ring_can_end_in_either_of_two_settled_states_by_the_order_in_which_its_gates_go
title: Crossed back after one or two changes, or after three from two of the four starts, a ring can end in either of two settled states by the order in which its gates go
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. run_word, witness, all_forks: the orders written out.
 2. nil, cons, append_one, terminal, agree, fork_excludes: a bounded response with one end, and that a fork is none.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ASecondCrossingAfterSomeChangesAndTheRunsThatCanFollowIt
import Theorems.Thm_APFSEO_Crossed_back_after_three_of_its_four_changes_a_ring_has_two_orders_open_and_yet_one_end_since_every_run_of_changes_from_there_stops_at_one_settled_state_in_at_most_five
import Definitions.Def_APFSEO_TheNineStatesThatCanFollowAnEarlyCrossingAndHowManyChangesAreLeft

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem nil (x : St) : Path x 0 x.2 :=
  ⟨fun _ => x.2,rfl,fun _ e => by omega,rfl⟩

theorem cons (x : St) {u v : Gates} {n : ℕ} (a : TurnsSome x.1 x.2 u)
    (r : Path (x.1,u) n v) : Path x (n+1) v := by
  obtain ⟨p,h,e,k⟩ := r
  refine ⟨fun | 0 => x.2 | i+1 => p i,rfl,?_,k⟩
  intro i hi
  cases i with
  | zero => exact (show TurnsSome x.1 x.2 (p 0) by rw [h]; exact a)
  | succ i => exact e i (by omega)

theorem append_one {x : St} {u v : Gates} {n : ℕ} (r : Path x n u)
    (a : TurnsSome x.1 u v) : Path x (n+1) v := by
  obtain ⟨p,h,e,rfl⟩ := r
  refine ⟨fun j => if j ≤ n then p j else v,by simp [h],?_,by simp⟩
  intro i hi
  dsimp
  by_cases eq : i = n
  · subst i; simpa using a
  · rw [if_pos (by omega : i ≤ n),if_pos (by omega : i+1 ≤ n)]
    exact e i (by omega)

/-- A finite bound actually yields a maximal run. -/
theorem terminal {x : St} (s : Settles x) : ∃ v, EndsAt x v := by
  obtain ⟨_,N,v,b⟩ := s
  by_contra! no
  have anyLength (n : ℕ) : ∃ u, Path x n u := by
    induction n with
    | zero => exact ⟨_,nil x⟩
    | succ n ih =>
      obtain ⟨u,r⟩ := ih
      have a : eightStep x.1 u ≠ u := fun e => no u ⟨e,n,r⟩
      exact ⟨_,append_one r ⟨a,fun _ => Or.inr rfl⟩⟩
  obtain ⟨u,r⟩ := anyLength (N+1)
  exact (Nat.not_succ_le_self N) (b _ _ r).1

theorem agree {x : St} {u v : Gates} (s : Settles x)
    (a : EndsAt x u) (b : EndsAt x v) : u = v := by
  obtain ⟨_,_,_,p⟩ := s
  obtain ⟨i,h⟩ := a.2
  obtain ⟨j,k⟩ := b.2
  exact ((p i _ h).2 a.1).trans ((p j _ k).2 b.1).symm

theorem run_word (x : St) (l : List (Fin 8)) (v : Gates) (h : word x l v) :
    Path x l.length v := by
  induction l generalizing x with
  | nil =>
    change x.2 = v at h
    subst v
    exact nil _
  | cons i l ih =>
    rw [word] at h
    exact cons x h.1 (ih _ h.2)

theorem witness (z : St) (hz : held z) (k : ℕ) (u v : List (Fin 8))
    (a : word (again z k) u z.2) (b : word (again z k) v (knock (knock z)).2) :
    fork z k := by
  have e : (again z k).1 = z.1 := Bool.not_not _
  have h := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1
  have q := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h).1
  exact ⟨⟨by rw [e]; exact hz,_,run_word _ _ _ a⟩,
    ⟨by rw [e,show z.1 = (knock (knock z)).1 from (Bool.not_not _).symm];exact q,
    _,run_word _ _ _ b⟩⟩

/-- Two actual terminal witnesses in each ambiguous case. -/
theorem all_forks (z : St) (hz : held z) (k : ℕ)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∧ z.1 = false) : fork z k := by
  rcases hk with rfl|rfl|⟨rfl,a⟩
  · rcases four z hz with rfl|rfl|rfl|rfl
    · exact witness _ hz _ [0] [2,0,1,3,5,6,7] (by decide) (by decide)
    · exact witness _ hz _ [0] [1,6,4,3,2,1,7] (by decide) (by decide)
    · exact witness _ hz _ [4] [3,2,1,4,5,7,6] (by decide) (by decide)
    · exact witness _ hz _ [4] [5,7,0,2,3,5,6] (by decide) (by decide)
  · rcases four z hz with rfl|rfl|rfl|rfl
    · exact witness _ hz _ [0,2] [0,1,3,5,6,7] (by decide) (by decide)
    · exact witness _ hz _ [0,1] [6,4,3,2,1,7] (by decide) (by decide)
    · exact witness _ hz _ [4,3] [2,1,4,5,7,6] (by decide) (by decide)
    · exact witness _ hz _ [4,5] [7,0,2,3,5,6] (by decide) (by decide)
  · rcases four z hz with rfl|rfl|rfl|rfl
    · contradiction
    · exact witness _ hz _ [0,1,6] [4,3,2,1,7] (by decide) (by decide)
    · contradiction
    · exact witness _ hz _ [4,5,7] [0,2,3,5,6] (by decide) (by decide)

theorem fork_excludes (z : St) (hz : held z) (k : ℕ) (h : fork z k) :
    ¬ Settles (again z k) := by
  intro s
  have e := agree s h.1 h.2
  rcases four z hz with rfl|rfl|rfl|rfl <;> exact absurd e (by decide)

end CausalOrder
