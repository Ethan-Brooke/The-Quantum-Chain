/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_chain_as_one_statement_a_knock_turns_the_modulators_outputs_a_quarter_a_count_of_pairs_the_turn_keeps_is_the_weight_and_the_turn_is_a_central_square_root_of_minus_one
title: The chain as one statement. A knock of Spencer-Brown's modulator turns its two outputs, read as signs, a
 quarter. A count on two-part numbers that has no three-way term, is kept by that quarter turn, is never below
 nought and is not raised by scaling down is the weight, up to the score of the unit. And where the turn done
 twice is minus the unit and no reading of an effect sees it, the turn is a central square root of minus one of
 the algebra that the effects and the two one-arm turns generate.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's words to this seat of 2026-12-03, 09:07 and 09:29 Pacific ("type it").
 CHAIN, version 2, of 09:22, whose call numbers are used below. The builder's theorem of 2026-11-26 on a knock
 read as signs (APFMark.Inside). His row 274 (APFOne.CrossingThm): no three-way term, with a thing and its
 opposite scoring alike, gives the parallelogram law. This seat's row 275 (APFSib.SpanThm): a score on n real
 parts with the law, never below nought and not raised by scaling down, is one symmetric table's. And this
 seat's result of this morning with no block (APFSib.ComplexFromPhasesNoBlock).
status: PROVED from the files named. The two ends are NOT JOINED: the count's side and the algebra's side share
 the calls and no data. That the algebra's turn is the knock on what is held, and that its readings are counts,
 is join 2 of the chain page and is not typed here.
the_calls_as_hypotheses: on the count's side, pairs_only is C5 and C15; the_turn_keeps_the_count is U1 said of
 the count at one place; not_below_nought is row 6 of the L1 table; scaling_down_scores_no_more is row 16. On
 the algebra's side, the_turn_twice_is_the_reverse is link D with C4; no_reading_of_an_effect_sees_the_turn is
 U1 said of every effect, with C9; the other six say what effects, readings, arms and a turn are.
the_calls_in_the_types: THREE CALLS ARE NOT IN THE HYPOTHESIS LIST BECAUSE THEY ARE IN THE TYPES. C6, a way
 holds a two-part number: the count is a function on pairs of reals. U2, numbers add and a number and its
 reverse cancel: the pairs are added and negated, and the algebra is a real algebra. U3, the transfer: the
 count is a function of the number alone.
the_calls_not_used: C1 to C3, C8, C10 to C14, C16 and C17, and U4 and U5, appear nowhere in this file. Most
 say where the setting comes from. C10, that the turn of one arm is seen, is not needed where the turn twice
 is minus the unit. C4 and C7 are theorems here, of the turn as written, at one place.
statement: in words.
 1. The quarter turn of a two-part number, done twice, is its reverse.
 2. With the modulator's ring settled, a knock is that quarter turn of its two outputs read as signs.
 3. A count the quarter turn keeps counts a number and its reverse alike.
 4. A count with no three-way term that the quarter turn keeps, never below nought and not raised by scaling
    down, is the score of the unit times the sum of the squares of the two parts.
 5. The chain: items 4 and the central square root of minus one, from the calls as named hypotheses.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Not claimed: that any hypothesis here
 follows from the six inputs; that the modulator's context is a context of the inputs.
-/
import Theorems.Thm_APFMark_a_knock_of_the_modulator_read_as_signs_is_the_carriers_quarter_turn_knocking_two_together_changes_none_of_the_carriers_records_and_knocking_one_alone_changes_a_cross_term
import Theorems.Thm_APFSib_a_score_on_eight_real_parts_that_meets_the_parallelogram_law_never_below_nought_and_not_raised_by_scaling_down_is_one_tables_so_with_the_tally_its_shares_are_the_worlds_weights
import Theorems.Thm_APFSib_complex_from_phases_with_no_block_a_quarter_turn_makes_the_generated_algebra_complex_outright_and_four_times_unseen_gives_an_ideal_where_the_turn_twice_is_minus_one
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.Chain

open APFMark.Inside

/-- **The quarter turn of a two-part number, done twice, is its reverse.** Links C′ and D: half of once round
is the turn. -/
theorem the_quarter_turn_of_a_two_part_number_done_twice_is_its_reverse (a b : ℝ) :
    ((-(-b, a).2, (-b, a).1) : ℝ × ℝ) = -(a, b) :=
  rfl

/-- **With the modulator's ring settled, a knock is the quarter turn of its two outputs read as signs.** The
builder's theorem of 26 November, said of the pair of outputs. -/
theorem with_the_ring_settled_a_knock_is_the_quarter_turn_of_the_pair_of_outputs_read_as_signs
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    ((outputsAsCoords (knockIn cellIn z)).1, (outputsAsCoords (knockIn cellIn z)).2.1) =
      (-(outputsAsCoords z).2.1, (outputsAsCoords z).1) := by
  rw [with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs z hz]
  rfl

/-- **A count the quarter turn keeps counts a number and its reverse alike.** C7 at one place, from U1. -/
theorem a_count_the_quarter_turn_keeps_counts_a_number_and_its_reverse_alike (S : ℝ × ℝ → ℝ)
    (the_turn_keeps_the_count : ∀ z : ℝ × ℝ, S (-z.2, z.1) = S z) (z : ℝ × ℝ) : S (-z) = S z :=
  (the_turn_keeps_the_count (-z.2, z.1)).trans (the_turn_keeps_the_count z)

/-- **The count is the weight.** A count on two-part numbers with no three-way term, kept by the quarter
turn, never below nought and not raised by scaling down, is the score of the unit times the sum of the squares
of the two parts. -/
theorem a_count_of_pairs_only_that_the_quarter_turn_keeps_never_below_nought_and_not_raised_by_scaling_down_is_the_weight
    (S : ℝ × ℝ → ℝ)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
    (the_turn_keeps_the_count : ∀ z : ℝ × ℝ, S (-z.2, z.1) = S z)
    (not_below_nought : ∀ z, 0 ≤ S z)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • z) ≤ S z)
    (a b : ℝ) : S (a, b) = S (1, 0) * (a * a + b * b) := by
  have heven := a_count_the_quarter_turn_keeps_counts_a_number_and_its_reverse_alike S
    the_turn_keeps_the_count
  have hP := APFOne.CrossingThm.no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law
    S pairs_only heven
  obtain ⟨G, -, hG⟩ :=
    APFSib.SpanThm.a_score_on_real_parts_that_meets_the_parallelogram_law_never_below_nought_and_not_raised_by_scaling_down_is_the_double_sum_of_a_symmetric_table
      (n := 2) (fun v => S (v 0, v 1))
      (fun v w => by simpa using hP (v 0, v 1) (w 0, w 1))
      (fun v => not_below_nought _)
      (fun t v h0 h1 => by simpa using scaling_down_scores_no_more t (v 0, v 1) h0 h1)
  have key : ∀ x y : ℝ,
      S (x, y) = x * G 0 0 * x + x * G 0 1 * y + (y * G 1 0 * x + y * G 1 1 * y) := by
    intro x y
    have h := hG ![x, y]
    simp only [Fin.sum_univ_two] at h
    simpa using h
  have e1 : S (0, 1) = S (1, 0) := by simpa using the_turn_keeps_the_count (1, 0)
  have e2 : S (-1, 1) = S (1, 1) := the_turn_keeps_the_count (1, 1)
  have k1 := key 0 1
  have k2 := key 1 0
  have k3 := key (-1) 1
  have k4 := key 1 1
  have k5 := key a b
  linear_combination k5 - (a * a) * k2 + (b * b) * (e1 - k1) + (a * b / 2) * (k3 - k4 - e2)

/-- **The chain as one statement.** From the calls as named hypotheses: the count is the weight, and the turn
is a central square root of minus one of the algebra that the effects and the two one-arm turns generate. The
two ends share the calls and no data. -/
theorem the_chain_from_the_calls_as_named_hypotheses_the_count_is_the_weight_and_the_generated_algebra_is_complex
    (S : ℝ × ℝ → ℝ)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
    (the_turn_keeps_the_count : ∀ z : ℝ × ℝ, S (-z.2, z.1) = S z)
    (not_below_nought : ∀ z, 0 ≤ S z)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • z) ≤ S z)
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (Ω : Set (A → ℝ)) (Eff : Set A) (u q₁ q₂ : A)
    (an_effect_is_its_own_adjoint : ∀ e ∈ Eff, star e = e)
    (the_readings_tell_self_adjoint_elements_apart :
      ∀ a b : A, star a = a → star b = b → (∀ ω ∈ Ω, ω a = ω b) → a = b)
    (the_first_arm_is_an_effect : q₁ ∈ Eff) (the_second_arm_is_an_effect : q₂ ∈ Eff)
    (the_two_arms_are_the_whole : q₁ + q₂ = 1)
    (the_turn_is_undone_by_its_adjoint : star u * u = 1 ∧ u * star u = 1)
    (no_reading_of_an_effect_sees_the_turn : ∀ ω ∈ Ω, ∀ e ∈ Eff, ω (star u * e * u) = ω e)
    (the_turn_twice_is_the_reverse : u * u = -1) :
    (∀ a b : ℝ, S (a, b) = S (1, 0) * (a * a + b * b)) ∧
      ∃ j ∈ StarAlgebra.adjoin ℝ (Eff ∪ {u * q₁ + q₂, q₁ + u * q₂}), j * j = -1 ∧
        ∀ b ∈ StarAlgebra.adjoin ℝ (Eff ∪ {u * q₁ + q₂, q₁ + u * q₂}), j * b = b * j :=
  ⟨a_count_of_pairs_only_that_the_quarter_turn_keeps_never_below_nought_and_not_raised_by_scaling_down_is_the_weight
      S pairs_only the_turn_keeps_the_count not_below_nought scaling_down_scores_no_more,
    APFSib.ComplexFromPhasesNoBlock.where_the_turn_applied_twice_is_minus_the_unit_the_turn_is_a_central_square_root_of_minus_one_of_the_generated_algebra
      Ω Eff u q₁ q₂ an_effect_is_its_own_adjoint the_readings_tell_self_adjoint_elements_apart
      the_first_arm_is_an_effect the_second_arm_is_an_effect the_two_arms_are_the_whole
      the_turn_is_undone_by_its_adjoint.1 the_turn_is_undone_by_its_adjoint.2
      no_reading_of_an_effect_sees_the_turn the_turn_twice_is_the_reverse⟩

end APFSib.Chain
