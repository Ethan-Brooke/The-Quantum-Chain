/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_the_strips_round_is_a_hold_one_to_one_its_reverse_three_rounds_and_a_record_is_the_form_settled_to_one_way_at_epsilon_while_holds_beside_it_change_and_cost_nothing
title: The strip's round is a hold in R 179's sense: one to one, its reverse three rounds, four rounds come back to
 nothing done, and both ways together leave nothing. A record read as the form settled to one way is something;
 its two settlings are each other's reverse and are told apart. Held both ways it costs nothing; settled it costs
 epsilon; a hold beside a record changes nothing recorded and costs nothing more
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:46 Pacific: "proceed", to this seat's offer of about
 08:45: the scope walk, and test 3 of the review of 08:21 (a record is S settled to one way). Drawn on: pass 605's
 strip form; R 179 (a hold, five clauses); B06's atoms AT42, AT44, AT48 and AT49 as Sib's MSG 365 splits them;
 the basement's "a kept record is a mark that stays drawn"; record 145 (a hold is the occupant's moments of
 re-entry superposed).
status: PROVED as stated, about SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. The round is one to one (R 179, clause 1).
 2. Its reverse, the round the other way, is three rounds: a run of knocks, as K2's walk back undoes a knock by
    three more (R 179, clause 4).
 3. Four rounds are nothing done, so every round is reached from doing nothing through rounds (R 179, clause 5).
 4. (Pass 605.) Held both ways together the form leaves nothing (R 179, clause 3, read on the form).
 5. Settled to one way, a form that is something stays something.
 6. The two settlings are each other's reverse and are told apart: one distinction, which way.
 7. Held both ways, the bill is nought: no record, no cost (AT48).
 8. Settled to one way, the bill is epsilon: one record, epsilon (AT44, with epsilon given).
 9. A hold beside a record changes nothing recorded (AT49) and costs nothing more.
 10. So settling is what costs: from held to settled the bill rises by exactly epsilon.
note: The reading. Test 3 asked whether a record can be read as the strip's form settled to one way. On that
 reading B06's atoms AT48 and AT49 and the one-distinction-one-record of AT42 are identities of the form (statements
 6 to 10), and the strip's round meets R 179's clauses 1, 3, 4 and 5 (statements 1 to 4). Clause 2 (keeps K1's
 table) is not typed here. These follow at once from the definitions; the content is the reading itself.
 What it does not do.
 - It does not derive epsilon, capacity or B06's cost: epsilon is a parameter.
 - It does not take any atom of B06 out of the count. B06 is an input, and only the author edits the inputs; a
   restatement takes an item out only by theorem (record 147).
 - It does not show that every record of the tree is a settling of the strip's form.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsFormSettledToOneWayAndTheBillEpsilonForEachFormDrawnAndNothingElse
import Theorems.Thm_APFOccupant_the_strips_superposition_form_one_round_is_the_knock_twice_round_the_sign_both_ways_together_nothing_record_144s_two_moves_are_rounds_and_walking_back_a_round_changes_it

set_option autoImplicit false

namespace APFOccupant.StripRecord

open APFOccupant.StripForm

theorem the_round_is_one_to_one {R : Type*} [Ring R] : Function.Bijective (round : R × R → R × R) :=
  ⟨fun a b h => by
      have := congrArg roundBack h
      rwa [(the_round_the_other_way_undoes_the_round a).1, (the_round_the_other_way_undoes_the_round b).1] at this,
    fun y => ⟨roundBack y, (the_round_the_other_way_undoes_the_round y).2⟩⟩

theorem its_reverse_is_three_rounds {R : Type*} [Ring R] (x : R × R) : roundBack x = round (round (round x)) := by
  rw [twice_round_is_the_sign, the_two_ways_round_differ_by_the_sign]

theorem four_rounds_come_back_to_nothing_done {R : Type*} [Ring R] : (round : R × R → R × R)^[4] = id := by
  funext x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  exact four_times_round_is_nothing x

theorem settled_one_way_the_form_is_something (s : Bool) (x : ℤ × ℤ) (hx : x ≠ 0) : settle s x ≠ 0 := by
  cases s
  · simp only [settle, Bool.false_eq_true, if_false]
    rw [the_two_ways_round_differ_by_the_sign]
    exact neg_ne_zero.mpr (one_way_alone_is_not_nothing x hx)
  · simp only [settle, if_true]
    exact one_way_alone_is_not_nothing x hx

theorem the_two_settlings_are_each_others_reverse {R : Type*} [Ring R] (x : R × R) :
    settle false x = -settle true x := by
  simp only [settle, Bool.false_eq_true, if_false, if_true]
  exact the_two_ways_round_differ_by_the_sign x

theorem the_two_settlings_are_told_apart (x : ℤ × ℤ) (hx : x ≠ 0) : settle true x ≠ settle false x := by
  rw [the_two_settlings_are_each_others_reverse]
  intro h
  have h2 : (2 : ℤ) • settle true x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h3 : settle true x = 0 := by
    rcases (smul_eq_zero.mp h2) with h4 | h4
    · norm_num at h4
    · exact h4
  exact settled_one_way_the_form_is_something true x hx h3

theorem no_record_no_cost (ε : ℕ) (x : ℤ × ℤ) : bill ε [bothWays x] = 0 := by
  simp [bill, held_both_ways_at_once_side_by_side_leaves_nothing]

theorem epsilon_for_a_record (ε : ℕ) (s : Bool) (x : ℤ × ℤ) (hx : x ≠ 0) : bill ε [settle s x] = ε := by
  simp [bill, settled_one_way_the_form_is_something s x hx]

theorem a_hold_beside_a_record_changes_nothing_recorded (s : Bool) (x y : ℤ × ℤ) :
    settle s y + bothWays x = settle s y := by
  rw [held_both_ways_at_once_side_by_side_leaves_nothing, add_zero]

theorem a_hold_beside_a_record_costs_nothing_more (ε : ℕ) (s : Bool) (x y : ℤ × ℤ) :
    bill ε [settle s y, bothWays x] = bill ε [settle s y] := by
  simp [bill, held_both_ways_at_once_side_by_side_leaves_nothing, List.countP_cons]

theorem settling_is_what_costs_epsilon (ε : ℕ) (s : Bool) (x : ℤ × ℤ) (hx : x ≠ 0) :
    bill ε [settle s x] = bill ε [bothWays x] + ε := by
  rw [no_record_no_cost, epsilon_for_a_record ε s x hx, zero_add]

end APFOccupant.StripRecord
