/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_under_record_106_one_context_holds_a_tally_only_up_to_capacity_over_epsilon_and_where_joining_stops_at_a_limit_pairs_only_on_finitely_many_held_states_leaves_a_count
title: Under record 106. One context holds a tally only up to its capacity over epsilon, so a way cannot always
 be joined once more there; where any two collections can be joined and the collections are finitely many, the
 ruled sentence of 19 November leaves nothing to count; where joining stops at a limit it leaves a count; and
 every tally is held somewhere in a family of contexts exactly when capacity over epsilon has no bound across it;
 and a context with room for fewer than three held ways holds no tally whose number is off the eight lines,
 while one with room for three holds two of a way and one of its quarter turn, of weight five
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder's RULING RECORD, record 106, written 2026-12-04 13:21 Pacific, read in full: the author
 to the builder at 12:52, 13:11 and 13:19 Pacific; item 2, "each held way uses epsilon of its context's
 capacity (B04). This is not a charge on the bill." The author to this seat, 13:21 Pacific: "i just ruled it".
 A statement, NOT a ruling to this seat. The ruled sentence of 2026-11-19 09:43 HST as the builder typed it on
 2026-11-20 (three collections together count what the three pairs count, less what the three count alone),
 restated as a hypothesis as in this seat's file of today, APFSib.TallyInOneContext, which is imported for
 statement 3. The arithmetic of statement 1 is on file for records since October in the builder's
 Thm_APFB05_support_novel_chain_capacity_bound (a chain of new records has at most C over epsilon members);
 here it is said of held ways. His file is not imported. The author to this seat, 13:24 Pacific: "could the
 circle be related to the walk out and the walk back at a tie - both paths are walked?" A question, NOT a
 ruling. On file and not imported: this seat's file of 2026-12-03 (a number is off the eight lines exactly when
 the mirror takes it to no knock of itself; two and one is off them and its square is three, four); this seat's
 file of 2026-11-27 (an undoing word turns by the conjugate of the loop word, and the two make five); the
 builder's file of 2026-11-20 (the three-four turn never comes back), the turn being the pull-back seat's of
 2026-11-16.
status: PROVED on their hypotheses. Capacity and epsilon are whole numbers in one common unit. No form of an
 input is declared, assumed or consumed, and no world of the six is built here. Record 106 enters only as the
 hypothesis that a tally of n ways is held in a context only where n times epsilon is at most the capacity.
 NOT typed: that a place holds a tally; that capacity over epsilon has no bound across the contexts; what a
 making reads.
statement: in words. (1) Where each held way uses epsilon of the capacity, a tally held in one context is at
 most the capacity over epsilon. (2) So in one context a way cannot always be joined once more. (3) Where any
 two collections can be joined and the collections are finitely many, the ruled sentence leaves every
 collection counting nothing. (4) Control. Where the tallies of one way run up to a limit and no further, and
 joining is had only where the joined tally is at most the limit, the tally times itself obeys the ruled
 sentence at every joining of three that is had, and it counts one at one. (5) Every tally is held in some
 context of a family exactly when capacity over epsilon has no bound across the family. (6) The two parts of
 a tally's number on one heading being u and v, the tally holds at least |u| + |v| ways. A context with room
 for fewer than three held ways holds no tally whose number is off the eight lines. (7) A context with room for
 three held ways holds one: two of a way and one of its quarter turn, of weight five. NOT typed here: that the
 number a loop carries is the number of the tally it walks.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_finitely_many_held_states_no_score_read_off_what_is_held_is_a_multiple_of_the_square_of_a_tally_and_a_bill_that_pays_for_a_record_once_is_bounded_so_it_is_no_such_score_either
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace APFSib.TallyUnderRecord106

/-- (1) Where each held way uses epsilon of the capacity, a tally of n ways held in one context has n at most
the capacity over epsilon. -/
theorem where_each_held_way_uses_epsilon_of_the_capacity_a_tally_held_in_one_context_is_at_most_capacity_over_epsilon
    (cap eps n : ℕ) (heps : 0 < eps) (h : n * eps ≤ cap) : n ≤ cap / eps :=
  (Nat.le_div_iff_mul_le heps).mpr h

/-- (2) So in one context it is not so that a tally of every size is held: a way cannot always be joined once
more. -/
theorem so_in_one_context_a_way_cannot_always_be_joined_once_more
    (cap eps : ℕ) (heps : 0 < eps) : ¬ ∀ n : ℕ, n * eps ≤ cap := by
  intro h
  have h1 := h (cap + 1)
  have h2 : cap + 1 ≤ (cap + 1) * eps := Nat.le_mul_of_pos_right _ heps
  omega

/-- (3) Where any two collections can be joined and the collections are finitely many, the ruled sentence
leaves every collection counting nothing. -/
theorem where_any_two_collections_can_be_joined_and_the_collections_are_finitely_many_the_ruled_sentence_leaves_nothing_to_count
    {C : Type*} [Finite C] (W : C → ℤ) (meet : C → C → C)
    (h : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (x : C) : W x = 0 :=
  APFSib.TallyInOneContext.under_the_ruled_sentence_on_finitely_many_collections_a_way_joined_to_itself_over_and_over_counts_nothing
    W meet h x (fun k => Nat.rec x (fun _ y => meet y x) k) rfl (fun _ => rfl) 0

/-- (4) Control. The tallies of one way up to a limit N are N + 1 held states. Joining is had only where the
joined tally is at most N. The tally times itself obeys the ruled sentence at every joining of three that is
had, and it counts one at one. -/
theorem control_where_joining_stops_at_a_limit_the_tally_times_itself_obeys_the_ruled_sentence_at_every_joining_that_is_had_and_counts_one_at_one
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ W : Fin (N + 1) → ℤ,
      W ⟨1, by omega⟩ = 1 ∧
      ∀ (a b c : Fin (N + 1)) (h : (a : ℕ) + (b : ℕ) + (c : ℕ) ≤ N),
        W ⟨(a : ℕ) + (b : ℕ) + (c : ℕ), by omega⟩ =
          W ⟨(a : ℕ) + (b : ℕ), by omega⟩ + W ⟨(a : ℕ) + (c : ℕ), by omega⟩ +
            W ⟨(b : ℕ) + (c : ℕ), by omega⟩ - W a - W b - W c := by
  refine ⟨fun n => ((n : ℕ) : ℤ) * ((n : ℕ) : ℤ), by norm_num, ?_⟩
  intro a b c h
  dsimp only
  push_cast
  ring

/-- (5) Every tally is held in some context of a family exactly when capacity over epsilon has no bound across
the family. -/
theorem every_tally_is_held_in_some_context_of_a_family_exactly_when_capacity_over_epsilon_has_no_bound_across_the_family
    {Ctx : Type*} (cap eps : Ctx → ℕ) (heps : ∀ g : Ctx, 0 < eps g) :
    (∀ n : ℕ, ∃ g : Ctx, n * eps g ≤ cap g) ↔ (∀ B : ℕ, ∃ g : Ctx, B ≤ cap g / eps g) := by
  constructor
  · intro h B
    obtain ⟨g, hg⟩ := h B
    exact ⟨g, (Nat.le_div_iff_mul_le (heps g)).mpr hg⟩
  · intro h n
    obtain ⟨g, hg⟩ := h n
    exact ⟨g, (Nat.le_div_iff_mul_le (heps g)).mp hg⟩

/-- (6) The two parts of a tally's number on one heading being u and v, the tally holds at least |u| + |v|
ways. Where each held way uses epsilon of the capacity, a context with room for fewer than three held ways
holds no tally whose number is off the eight lines. -/
theorem a_context_with_room_for_fewer_than_three_held_ways_holds_no_tally_whose_number_is_off_the_eight_lines
    (cap eps : ℕ) (u v : ℤ) (hroom : cap < 3 * eps)
    (hheld : (u.natAbs + v.natAbs) * eps ≤ cap) :
    u * v * (u * u - v * v) = 0 := by
  have h2 : u.natAbs + v.natAbs < 3 := by
    by_contra hc
    have h3 : 3 * eps ≤ (u.natAbs + v.natAbs) * eps := Nat.mul_le_mul_right eps (by omega)
    omega
  have hu1 : -2 ≤ u := by omega
  have hu2 : u ≤ 2 := by omega
  have hv1 : -2 ≤ v := by omega
  have hv2 : v ≤ 2 := by omega
  interval_cases u <;> interval_cases v <;> omega

/-- (7) A context with room for three held ways holds a tally whose number is off the eight lines: two of a
way and one of its quarter turn. Its weight is five. -/
theorem a_context_with_room_for_three_held_ways_holds_a_tally_whose_number_is_off_the_eight_lines_two_of_a_way_and_one_of_its_quarter_turn_of_weight_five
    (cap eps : ℕ) (hroom : 3 * eps ≤ cap) :
    ∃ u v : ℤ, (u.natAbs + v.natAbs) * eps ≤ cap ∧ u * v * (u * u - v * v) ≠ 0 ∧ u * u + v * v = 5 := by
  have h3 : (2 : ℤ).natAbs + (1 : ℤ).natAbs = 3 := by decide
  refine ⟨2, 1, ?_, by decide, by decide⟩
  rw [h3]
  exact hroom

end APFSib.TallyUnderRecord106
