/-
name: APFSeeker_One_fixed_list_blanks_a_ring_crossed_back_after_one_change_from_every_settled_start_and_from_the_blank_ring_two_lists_of_three_lead_to_two_settled_ends
title: One fixed list blanks a ring crossed back after one change, from every settled start, and from the blank ring two lists of three lead to two settled ends
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. entry, wait_any, after_delay: into the blank state and any number of rounds there.
 2. after_exit, opposite: the two ends are half a turn apart.
 3. legal, path, effective_append: every step changes something.
note: A Seeker side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ListsOfGatesToRefreshAndTheTwoWaysOutOfTheBlankRing
import Theorems.Thm_APFSEO_A_crossing_is_safe_exactly_when_it_wakes_the_ring_and_leaves_no_way_to_the_state_with_all_eight_gates_blank_so_shutting_out_that_one_state_gives_the_count_of_knocks
import Definitions.Def_APFSEO_TheStateWithAllGatesBlankAndHistoriesThatShutItOut

set_option autoImplicit false

namespace Blank362

open LawsOfForm CausalOrder OwnMotion

open APFPaper5.K1.SideAndRing (St held knock)

open APFSib.E4AsWritten (TurnsSome)

theorem legal {d : Bool} {u : Gates} {q : Selection} (h : refresh d u q ≠ u) :
    TurnsSome d u (refresh d u q) := by
  refine ⟨h,fun i => ?_⟩
  unfold refresh
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem path (d : Bool) (u : Gates) (l : List Selection)
    (h : effective d u l = true) :
    CausalOrder.Path (d,u) l.length (finish d u l) := by
  induction l generalizing u with
  | nil => exact CausalOrder.nil (d,u)
  | cons q l ih =>
    rw [effective,Bool.and_eq_true] at h
    exact CausalOrder.cons (d,u) (legal (of_decide_eq_true h.1)) (ih _ h.2)

theorem entry (z : St) (hz : held z) :
    (again z 1).1 = z.1 ∧ (pulse 1 z).2 ≠ z.2 ∧
    effective z.1 (again z 1).2 enter = true ∧ finish z.1 (again z 1).2 enter = dark := by
  rcases OwnMotion.four z hz with rfl|rfl|rfl|rfl <;> decide

theorem after_delay (d : Bool) (n : ℕ) :
    effective d dark (delay n) = true ∧ finish d dark (delay n) = dark := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := oscillates d
    have e (u : Gates) : refresh d u allEight = eightStep d u := rfl
    simp only [delay,effective,e,finish,List.foldl_cons,b, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨a,Ne.symm a,ih.1⟩,ih.2⟩

theorem after_exit (d b : Bool) :
    effective d dark (exitMasks b) = true ∧
    (d,finish d dark (exitMasks b)) = target d b ∧ held (target d b) ∧
    (target d b).1 = d ∧ (target d b).2 3 = (d == b) := by
  cases d <;> cases b <;> decide

theorem opposite (d : Bool) :
    target d true = knock (knock (target d false)) ∧
    (target d true).2 3 ≠ (target d false).2 3 := by
  cases d <;> decide

theorem effective_append (d : Bool) (u : Gates) (l r : List Selection) :
    effective d u (l ++ r) = (effective d u l && effective d (finish d u l) r) := by
  induction l generalizing u with
  | nil => rfl
  | cons q l ih => simp only [List.cons_append,effective,finish,List.foldl_cons,ih,Bool.and_assoc]

theorem wait_any (z : St) (hz : held z) (n : ℕ) :
    effective z.1 (again z 1).2 (enter ++ delay n) = true ∧
    finish z.1 (again z 1).2 (enter ++ delay n) = dark := by
  obtain ⟨_,_,h,k⟩ := entry z hz
  rw [effective_append,h,k]
  unfold finish at k ⊢
  rw [List.foldl_append,k]
  exact after_delay z.1 n

end Blank362
