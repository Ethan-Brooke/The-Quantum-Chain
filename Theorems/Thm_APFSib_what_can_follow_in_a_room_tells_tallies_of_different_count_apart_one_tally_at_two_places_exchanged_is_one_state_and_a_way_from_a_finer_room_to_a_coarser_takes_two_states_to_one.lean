/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_what_can_follow_in_a_room_tells_tallies_of_different_count_apart_one_tally_at_two_places_exchanged_is_one_state_and_a_way_from_a_finer_room_to_a_coarser_takes_two_states_to_one
title: States and tallies. In a room, what can follow tells two tallies of different count apart, so a tally and
 the same tally with a way and its reverse more have one number and are still told apart. One tally at two
 places, exchanged, is the same state, and places that hold one tally share the room. A larger room holds more
 differences on a heading, so every way from a finer room to a coarser takes two states to one; where what
 keeps no record erases nothing such a way keeps a record and bills at least epsilon; and no way that erases
 nothing runs that way at all
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 14:28 Pacific: "I think we can derive all of what we need here now,
 lets give it a shot". A direction, NOT a ruling. His words of 14:19 ("what is the diff between a state and a
 tally? where are states used?") and 14:24 ("my gut is that there can be multiple places in a state that have
 the same tally ... think about atoms even"). The builder's RULING RECORD, record 106 (13:21 Pacific): each held
 way uses epsilon of its context's capacity. Inputs B01 and B04 at revision 2026-11-28.1, by their wordings.
 The author's rulings of 2026-11-18, by the pull-back seat's records: 14:37 HST, "a process that keeps no
 record erases nothing"; 15:17 HST, a context has finitely many held states; 16:58 HST, every way in a family
 that keeps no record has a way back that keeps no record. The pull-back seat's pass 131 types, by its record,
 that no such way joins two contexts of a family that hold different numbers; its file is not in this tree
 and was NOT read, and statements 6 to 8 say the like on bare finite types. Its tee-up of that day says by
 hand that the coarser and the finer are joined, if at all, by a reading that erases. Imported: the builder's
 row 354 (pass 362) and with it this seat's tally definitions of 2026-12-01.
status: PROVED on their hypotheses. No form of an input is declared, assumed or consumed, and no world of the
 six is built here. READINGS, named and not typed: that holding further ways at a place is something that can
 follow; that by B01 two tallies told apart by what can follow are two objects; that the held states of a
 context include what a heading holds, by its two differences. Statement 7 takes "what keeps no record erases
 nothing" as a hypothesis on the ways between two contexts. NOT typed: that both of two tied walks are walked;
 that numbers add where ways meet; that the count at a making is a multiple of the weight; that a place holds
 a tally; that the room has no bound across contexts.
statement: in words. The room N of a context is its capacity over epsilon, and a tally fits it when its count
 of ways is at most N. (1) Two tallies of which the first fits the room and holds fewer ways: there is a tally
 of ways that can be held with the first in the room and not with the second. (2) A tally and the same tally
 with a way and its reverse more have one number, and are told apart in that way. (3) A state gives each place
 a tally. Where two places hold one tally, the state with the two places exchanged is the same state.
 (4) Places that hold one tally share the room: their number times the tally's count is at most the room.
 (5) A larger room holds more pairs of differences on a heading. (6) No way that erases nothing runs from a
 context that holds more states to one that holds fewer. (7) Where a way that keeps no record erases nothing,
 every way from a context that holds more states to one that holds fewer keeps a record and bills at least
 epsilon. (8) Control. A way that erases nothing runs from the one that holds fewer to the one that holds more.
 (9) So every way from the differences of a larger room to those of a smaller takes two of them to one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K1_on_Sibs_tallies_one_tally_of_each_number_holds_no_way_with_its_reverse_and_where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_none_the_job_does_not_read
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open APFSib.UnitWays APFPaper5.K1.LeastCountTally

namespace APFSib.StatesAndTallies

/-- (1) Two tallies of which the first fits the room and holds fewer ways: there is a tally of ways that can be
held with the first in the room and not with the second. -/
theorem what_can_follow_in_a_room_tells_two_tallies_of_different_count_apart
    (n n' : Tally) (N : ℤ) (hfit : ∑ w, n w ≤ N) (hlt : ∑ w, n w < ∑ w, n' w) :
    ∃ m : Tally, (∀ w, 0 ≤ m w) ∧ ∑ w, (n w + m w) ≤ N ∧ ¬ (∑ w, (n' w + m w) ≤ N) := by
  have h1 : ∑ v, single (true, false, false) v = 1 := by simp [single]
  refine ⟨fun v => (N - ∑ u, n u) * single (true, false, false) v, fun w => ?_, ?_, ?_⟩
  · have hs : (0 : ℤ) ≤ single (true, false, false) w := by
      unfold single
      split <;> norm_num
    have h0 : 0 ≤ N - ∑ u, n u := by linarith
    exact mul_nonneg h0 hs
  · show ∑ w, (n w + (N - ∑ u, n u) * single (true, false, false) w) ≤ N
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    linarith
  · show ¬ (∑ w, (n' w + (N - ∑ u, n u) * single (true, false, false) w) ≤ N)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    intro h
    linarith

/-- (2) A tally and the same tally with a way and its reverse more have one number, and are told apart by what
can follow in a room that holds the first. -/
theorem a_tally_and_the_same_with_a_way_and_its_reverse_more_have_one_number_and_are_told_apart_by_what_can_follow
    (n : Tally) (w : UWay) (N : ℤ) (hfit : ∑ v, n v ≤ N) :
    numT (fun v => n v + single w v + single (oppU w) v) = numT n ∧
      ∃ m : Tally, (∀ v, 0 ≤ m v) ∧ ∑ v, (n v + m v) ≤ N ∧
        ¬ (∑ v, ((n v + single w v + single (oppU w) v) + m v) ≤ N) := by
  constructor
  · have h : numT (fun v => n v + single w v + single (oppU w) v - single w v - single (oppU w) v) =
        numT (fun v => n v + single w v + single (oppU w) v) :=
      taking_away_a_way_and_its_reverse_keeps_the_number (fun v => n v + single w v + single (oppU w) v) w
    have e : (fun v => n v + single w v + single (oppU w) v - single w v - single (oppU w) v) = n := by
      funext v
      ring
    rw [e] at h
    exact h.symm
  · have h1 : ∑ v, single w v = 1 := by simp [single]
    have h2 : ∑ v, single (oppU w) v = 1 := by simp [single]
    have hc : ∑ v, n v < ∑ v, (n v + single w v + single (oppU w) v) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
      linarith
    exact what_can_follow_in_a_room_tells_two_tallies_of_different_count_apart n _ N hfit hc

/-- (3) Where two places hold one tally, the state with the two places exchanged is the same state. -/
theorem one_tally_at_two_places_exchanged_is_the_same_state
    {P : Type*} [DecidableEq P] (s : P → Tally) (p q : P) (h : s p = s q) :
    (fun r => s (Equiv.swap p q r)) = s := by
  funext r
  by_cases hp : r = p
  · subst hp
    rw [Equiv.swap_apply_left]
    exact h.symm
  · by_cases hq : r = q
    · subst hq
      rw [Equiv.swap_apply_right]
      exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq]

/-- (4) Places that hold one tally share the room: their number times the tally's count is at most the room. -/
theorem places_that_hold_one_tally_share_the_room
    {P : Type*} [Fintype P] (s : P → Tally) (hs : ∀ p w, 0 ≤ s p w) (N : ℤ)
    (hroom : ∑ p, ∑ w, s p w ≤ N) (S : Finset P) (c : ℤ) (hS : ∀ p ∈ S, ∑ w, s p w = c) :
    (S.card : ℤ) * c ≤ N := by
  have h1 : ∑ p ∈ S, ∑ w, s p w = (S.card : ℤ) * c := by
    rw [Finset.sum_congr rfl hS, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ p ∈ S, ∑ w, s p w ≤ ∑ p, ∑ w, s p w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun p _ _ => Finset.sum_nonneg (fun w _ => hs p w))
  linarith

/-- (5) A larger room holds more pairs of differences on a heading. -/
theorem a_larger_room_holds_more_differences_on_a_heading (N M : ℕ) (h : N < M) :
    (((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
        (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ N)).card <
      (((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
        (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ M)).card := by
  apply Finset.card_lt_card
  refine ⟨fun p hp => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · have hm : ((M : ℤ), (0 : ℤ)) ∈ ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
        (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ M) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    have hn := hsub hm
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hn
    omega

/-- (6) No way that erases nothing runs from a context that holds more states to one that holds fewer. -/
theorem no_way_that_erases_nothing_runs_from_a_context_that_holds_more_states_to_one_that_holds_fewer
    {A B : Type*} [Fintype A] [Fintype B] (h : Fintype.card B < Fintype.card A) :
    ¬ ∃ g : A → B, Function.Injective g := by
  rintro ⟨g, hg⟩
  have h1 := Fintype.card_le_of_injective g hg
  omega

/-- (7) Where a way that keeps no record erases nothing, every way from a context that holds more states to
one that holds fewer keeps a record and bills at least epsilon. -/
theorem where_what_keeps_no_record_erases_nothing_a_way_from_more_states_to_fewer_keeps_a_record_and_bills_at_least_epsilon
    {A B : Type*} [Fintype A] [Fintype B] (h : Fintype.card B < Fintype.card A)
    (keeps : (A → B) → ℕ) (hE : ∀ f : A → B, keeps f = 0 → Function.Injective f)
    (eps : ℕ) (f : A → B) : 1 ≤ keeps f ∧ eps ≤ eps * keeps f := by
  have h1 : 1 ≤ keeps f := by
    by_contra hc
    have h0 : keeps f = 0 := by omega
    exact no_way_that_erases_nothing_runs_from_a_context_that_holds_more_states_to_one_that_holds_fewer h
      ⟨f, hE f h0⟩
  exact ⟨h1, Nat.le_mul_of_pos_right eps h1⟩

/-- (8) Control. A way that erases nothing runs from the context that holds fewer states to the one that holds
more. -/
theorem control_a_way_that_erases_nothing_runs_from_fewer_states_to_more
    {A B : Type*} [Fintype A] [Fintype B] (h : Fintype.card B < Fintype.card A) :
    ∃ f : B → A, Function.Injective f := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h.le
  exact ⟨e, e.injective⟩

/-- (9) So every way from the differences a larger room holds on a heading to those a smaller room holds takes
two of them to one. -/
theorem every_way_from_the_differences_of_a_larger_room_to_those_of_a_smaller_takes_two_of_them_to_one
    (N M : ℕ) (h : N < M)
    (f : ↥(((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
          (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ M)) →
        ↥(((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
          (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ N))) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  rw [Fintype.card_coe, Fintype.card_coe]
  exact a_larger_room_holds_more_differences_on_a_heading N M h

end APFSib.StatesAndTallies
