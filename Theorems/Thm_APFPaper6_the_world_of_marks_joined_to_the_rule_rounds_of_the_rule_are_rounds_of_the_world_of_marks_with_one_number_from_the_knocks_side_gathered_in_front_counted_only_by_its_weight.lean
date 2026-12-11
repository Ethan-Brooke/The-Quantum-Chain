/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper6_the_world_of_marks_joined_to_the_rule_rounds_of_the_rule_are_rounds_of_the_world_of_marks_with_one_number_from_the_knocks_side_gathered_in_front_counted_only_by_its_weight
title: The world of marks joined to the rule. Rounds of the rule are rounds of the world of marks with one number
 from the knock's side gathered in front, counted only by its weight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 07:24 Pacific: "Yes let's do 1,2,3, should we have
 sib do 3 while you do 1 and 2", to this seat's list of 07:20, whose item 2 was this join. A direction; not a
 ruling. Sib's index, version 16, section 8, item 23: which of the two is to be kept, the rule with its three
 corners or the world of marks with one turn for all three, is this seat's to weigh. Built on: Sib's row 442,
 statement 11 (each round of the rule, so laid, is a round of the world of marks ending with two-less-two-units
 from the near side); Sib's row 448, statement 1 (a common number from the near side is counted by its weight);
 Sib's row 446, statements 1 and 6; row 443, statement 3. The world of marks' own status line names as supplied
 "that the three turns act alike".
status: PROVED. No definition is added. Said of the world of marks on the grid (the turn to the next axis and its
 ticks), the grid's one-axis rule, Sib's laying with the two middle parts turned over, and the grid's numbers.
statement: in words. "The gathered number" is two-less-two-units, the number with parts 2, -2, 0, 0.
 1. In place, three turns of the world of marks are the product by two-and-two-units from the near side; with
    two-less-two-units after them they are eight times the number, as one round of the rule in place is.
 2. The number that does it is fixed: a number on the first heading that makes three turns in place eight
    times every number is two-less-two-units.
 3. A number on the first heading from the near side goes with the turn to the next axis, with every tick of
    the world of marks onto any axis, and with the knock.
 4. So it goes with any run of rounds of the world of marks.
 5. The join. Any count of rounds of the rule, on a field laid with its two middle parts turned over, is that
    count of rounds of the world of marks with the count's power of the gathered number in front.
 6. The gathered number has weight eight. Six turns of the world of marks in place are the knock, eightfold;
    over two rounds the gathered number is the knock done back, eightfold, and takes that knock back. Four
    rounds' power is minus sixty-four; eight rounds' is plain. Read through the renaming, two rounds' power is
    the knock forward.
 7. The pair number of two numbers, each with the count's power of the gathered number in front, is their
    pair number times eight to that count.
 8. Control. Set against a number that does not go round, the gathered number is seen.
note: What it shows. The rule and the world of marks are one world up to one number from the knock's side each
 round. That number goes with every tick and with the knock, so however it is spread over a round it gathers in
 front as its power (3 to 5). That fits Sib's finding that no laying removes it, only moves it (row 446). Its phase is an
 eighth turn back on the knock's own circle, so over two rounds it takes back the knock that the world of marks'
 six turns hold (6). Every count sees it only by its weight (7; Sib, rows 448 and 449, for the pair number on
 six headings and the chain's score). It is seen only against something that does not go round (8). THIS
 SEAT'S CHOICE, IN ITS LANE: the rule is kept as the model of record. It is the grid's product read on six
 headings, and its round in place is plain. The world of marks is filed as Spencer-Brown's reading of it: one
 turn for all three axes, supplied, carrying the knock as a phase of an eighth turn a round. Nothing counted
 depends on the choice. Neither is reached by the chain's ends. BY HAND, NOT TYPED: a phase every way shares,
 moving on alike each round, is the status of the zero of energy in quantum mechanics: unseen in every
 comparison of ways that share it, seen only against one that does not. WHAT IT DOES NOT SHOW. That nothing on
 file is such a reference. Fields laid otherwise than through row 442. That the rule on file is the ledger's
 rule. That eightStep matches Chapter 11 of Laws of Form. That any premise follows from FOUNDATION_INPUTS. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_ATurnInPlace
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Theorems.Thm_APFSib_the_builders_world_of_marks_and_the_mended_one_are_one_world_under_a_renaming_that_keeps_the_product_so_what_is_on_file_of_one_holds_of_the_other_and_the_builders_is_the_rule
import Theorems.Thm_APFSib_a_common_factor_from_the_near_side_is_counted_only_by_its_weight_so_the_eighth_turn_a_round_holds_is_not_counted_where_ways_meet_and_a_common_factor_from_the_far_side_is_counted
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFPaper6.TheWorldOfMarksJoinedToTheRule

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFSib.MendedMarks

/-- **1. In place, three turns of the world of marks are the product by two-and-two-units from the near side;
with two-less-two-units after them they are eight times the number, as one round of the rule in place is.** -/
theorem in_place_three_turns_of_the_world_of_marks_are_two_and_two_units_and_two_less_two_units_after_them_makes_eight
    (x : Num4) :
    relay (relay (relay x)) = qmul ⟨2, 2, 0, 0⟩ x ∧
      qmul ⟨2, -2, 0, 0⟩ (relay (relay (relay x))) = nscale 8 x := by
  refine ⟨?_, ?_⟩ <;> simp only [relay, qmul, nscale, Num4.mk.injEq] <;> refine ⟨by ring, by ring, by ring, by ring⟩

/-- **2. The number that does it is fixed.** A number on the first heading that, after three turns in place,
makes every number eight times itself is two-less-two-units. -/
theorem the_number_on_the_first_heading_that_makes_three_turns_eight_times_is_two_less_two_units (p q : ℤ) :
    (∀ x : Num4, qmul ⟨p, q, 0, 0⟩ (relay (relay (relay x))) = nscale 8 x) ↔ p = 2 ∧ q = -2 := by
  constructor
  · intro h
    have h1 := h ⟨1, 0, 0, 0⟩
    simp only [relay, qmul, nscale, Num4.mk.injEq] at h1
    obtain ⟨h1a, h1b, -, -⟩ := h1
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩ x
    exact (in_place_three_turns_of_the_world_of_marks_are_two_and_two_units_and_two_less_two_units_after_them_makes_eight x).2

/-- **3. A number on the first heading from the near side goes with the turn to the next axis, with every tick
of the world of marks onto any axis, and with the knock.** -/
theorem a_number_on_the_first_heading_from_the_near_side_goes_with_the_turn_every_tick_and_the_knock
    (a b : ℤ) :
    (∀ q : Num4, relay (qmul ⟨a, b, 0, 0⟩ q) = qmul ⟨a, b, 0, 0⟩ (relay q)) ∧
      (∀ (k : Fin 3) (ψ : V3 → Num4),
        tickField k (fun p => qmul ⟨a, b, 0, 0⟩ (ψ p)) = fun p => qmul ⟨a, b, 0, 0⟩ (tickField k ψ p)) ∧
      ∀ q : Num4, qmul ⟨a, b, 0, 0⟩ (turnInPlace ⟨0, 1, 0, 0⟩ q) =
        turnInPlace ⟨0, 1, 0, 0⟩ (qmul ⟨a, b, 0, 0⟩ q) := by
  refine ⟨fun q => ?_, fun k ψ => ?_, fun q => ?_⟩
  · simp only [relay, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  · funext p
    simp only [tickField, relay, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  · simp only [turnInPlace, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

/-- **4. So it goes with a whole round, and with any run of rounds.** -/
theorem a_number_on_the_first_heading_from_the_near_side_goes_with_any_run_of_rounds_of_the_world_of_marks
    (a b : ℤ) (n : ℕ) (ψ : V3 → Num4) :
    (fun φ : V3 → Num4 => tickField 0 (tickField 2 (tickField 1 φ)))^[n] (fun p => qmul ⟨a, b, 0, 0⟩ (ψ p)) = fun p => qmul ⟨a, b, 0, 0⟩ ((fun φ : V3 → Num4 => tickField 0 (tickField 2 (tickField 1 φ)))^[n] ψ p) := by
  have h3 := (a_number_on_the_first_heading_from_the_near_side_goes_with_the_turn_every_tick_and_the_knock a b).2.1
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : tickField 0 (tickField 2 (tickField 1 (fun p => qmul ⟨a, b, 0, 0⟩ (ψ p)))) =
        fun p => qmul ⟨a, b, 0, 0⟩ (tickField 0 (tickField 2 (tickField 1 ψ)) p) := by
      simp only [h3]
    rw [this, ih]

/-- **5. The join.** Any count of rounds of the rule, on a field laid with its two middle parts turned over, is
that count of rounds of the world of marks with the count's power of two-less-two-units gathered in front, from
the near side. -/
theorem any_count_of_rounds_of_the_rule_is_that_count_of_rounds_of_the_world_of_marks_with_one_number_gathered_in_front
    (ψ : V3 → Num4) (n : ℕ) :
    (fun Ψ : V3 → Headings6 => fieldStep3N (fieldStep3N (fieldStep3N Ψ)))^[n]
        (fun p => laidFirst (midOver (ψ p))) =
      fun p => laidFirst (midOver ((fun q => qmul ⟨2, -2, 0, 0⟩ q)^[n] ((fun φ : V3 → Num4 => tickField 0 (tickField 2 (tickField 1 φ)))^[n] ψ p))) := by
  rw [APFSib.OneWorldUnderARenaming.any_count_of_rounds_of_the_rule_on_a_field_laid_with_its_two_middle_parts_turned_over_is_that_count_of_rounds_of_the_builders_world_of_marks]
  have h3 := (a_number_on_the_first_heading_from_the_near_side_goes_with_the_turn_every_tick_and_the_knock 2 (-2)).2.1
  have hm : ∀ (m : ℕ) (φ : V3 → Num4),
      tickField 0 (tickField 2 (tickField 1 (fun p => (fun q => qmul ⟨2, -2, 0, 0⟩ q)^[m] (φ p)))) =
        fun p => (fun q => qmul ⟨2, -2, 0, 0⟩ q)^[m] (tickField 0 (tickField 2 (tickField 1 φ)) p) := by
    intro m
    induction m with
    | zero => intro φ; rfl
    | succ m ih =>
      intro φ
      simp only [Function.iterate_succ_apply]
      rw [ih (fun p => qmul ⟨2, -2, 0, 0⟩ (φ p))]
      simp only [h3]
  have hn : ∀ (n : ℕ) (ψ : V3 → Num4),
      (fun φ : V3 → Num4 => fun p' => qmul ⟨2, -2, 0, 0⟩ (tickField 0 (tickField 2 (tickField 1 φ)) p'))^[n] ψ =
        fun p => (fun q => qmul ⟨2, -2, 0, 0⟩ q)^[n]
          ((fun φ : V3 → Num4 => tickField 0 (tickField 2 (tickField 1 φ)))^[n] ψ p) := by
    intro n
    induction n with
    | zero => intro ψ; rfl
    | succ n ih =>
      intro ψ
      rw [Function.iterate_succ_apply', ih]
      funext p
      rw [hm n, Function.iterate_succ_apply' (fun q => qmul ⟨2, -2, 0, 0⟩ q),
        Function.iterate_succ_apply' (fun φ : V3 → Num4 => tickField 0 (tickField 2 (tickField 1 φ)))]
  rw [hn n ψ]

/-- **6. What the gathered number is.** Its weight is eight. Six turns of the world of marks in place are the knock,
eightfold; over two rounds the gathered number is the knock done back, eightfold, so it takes that knock back and
leaves sixty-four times the number. Four rounds' number is minus sixty-four; eight rounds' is plain. Read through
the renaming, two rounds' number is the knock forward: which way round it is counted is a naming. -/
theorem the_gathered_number_has_weight_eight_and_over_two_rounds_takes_back_the_knock_that_six_turns_hold
    (x : Num4) :
    weight ⟨2, -2, 0, 0⟩ = 8 ∧
      relay (relay (relay (relay (relay (relay x))))) = nscale 8 (turnInPlace ⟨0, 1, 0, 0⟩ x) ∧
      qmul ⟨2, -2, 0, 0⟩ (qmul ⟨2, -2, 0, 0⟩ x) = nscale 8 (turnInPlace ⟨0, -1, 0, 0⟩ x) ∧
      qmul ⟨2, -2, 0, 0⟩ (qmul ⟨2, -2, 0, 0⟩ (relay (relay (relay (relay (relay (relay x))))))) =
        nscale 64 x ∧
      (fun q => qmul ⟨2, -2, 0, 0⟩ q)^[4] x = nscale (-64) x ∧
      (fun q => qmul ⟨2, -2, 0, 0⟩ q)^[8] x = nscale 4096 x ∧
      midOver (qmul ⟨2, -2, 0, 0⟩ (qmul ⟨2, -2, 0, 0⟩ x)) = nscale 8 (turnInPlace ⟨0, 1, 0, 0⟩ (midOver x)) := by
  have h6 : relay (relay (relay (relay (relay (relay x))))) = nscale 8 (turnInPlace ⟨0, 1, 0, 0⟩ x) := by
    simp only [relay, nscale, turnInPlace, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  have h2 : ∀ y : Num4, qmul ⟨2, -2, 0, 0⟩ (qmul ⟨2, -2, 0, 0⟩ y) = nscale 8 (turnInPlace ⟨0, -1, 0, 0⟩ y) := by
    intro y; simp only [nscale, turnInPlace, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  have h4 : ∀ y : Num4, (fun q => qmul ⟨2, -2, 0, 0⟩ q)^[4] y = nscale (-64) y := by
    intro y
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [h2, h2]
    simp only [nscale, turnInPlace, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨by simp [weight], h6, h2 x, ?_, h4 x, ?_, ?_⟩
  · rw [h6, h2]; simp only [nscale, turnInPlace, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  · rw [show (8 : ℕ) = 4 + 4 from rfl, Function.iterate_add_apply, h4, h4]
    simp only [nscale, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  · simp only [midOver, nscale, turnInPlace, qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

/-- **7. Every count sees the gathered number only by its weight.** The pair number of two numbers, each with
the count's power of it in front, is their pair number times eight to that count. -/
theorem the_pair_number_of_two_numbers_with_the_gathered_number_in_front_is_their_pair_number_times_eight_a_round
    (n : ℕ) (x y : Num4) :
    qmul (qconj ((fun q => qmul ⟨2, -2, 0, 0⟩ q)^[n] x)) ((fun q => qmul ⟨2, -2, 0, 0⟩ q)^[n] y) =
      nscale (8 ^ n) (qmul (qconj x) y) := by
  induction n with
  | zero => simp only [Function.iterate_zero, id, pow_zero, nscale, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      APFSib.ACommonFactorIsCountedByItsWeight.the_pair_number_of_two_numbers_each_times_one_number_from_the_near_side_is_their_pair_number_times_that_numbers_weight,
      ih]
    simp only [nscale, weight, pow_succ, Num4.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **8. Control: set against a number that does not go round, the gathered number is seen.** The pair number of
one against one round's number in front of one is two-less-two-units, which is no whole multiple of one. -/
theorem set_against_a_number_that_does_not_go_round_the_gathered_number_is_seen :
    qmul (qconj ⟨1, 0, 0, 0⟩) (qmul ⟨2, -2, 0, 0⟩ ⟨1, 0, 0, 0⟩) = ⟨2, -2, 0, 0⟩ ∧
      ∀ k : ℤ, (⟨2, -2, 0, 0⟩ : Num4) ≠ nscale k ⟨1, 0, 0, 0⟩ := by
  refine ⟨?_, fun k h => ?_⟩
  · simp only [qconj, qmul, Num4.mk.injEq]; norm_num
  · simp only [nscale, Num4.mk.injEq] at h
    obtain ⟨-, h2, -, -⟩ := h
    norm_num at h2

end APFPaper6.TheWorldOfMarksJoinedToTheRule
