/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_weights_between_the_six_headings
title: The weights between sides of different marks at the place with three marks: after a making the two sides of each other mark weigh the same; the table of these weights is never below nought and has combinations that weigh nothing, so the six headings are not a counted family; on one mark it is K1's score
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. NOTE_derivation_pass_86, section 8: "A score between sides of different marks.
 The spine path's K1 is said of one context. The number that would stand there is a weight of what is
 held, not a count of records." The pull-back seat's Def_APFPaper5_K1_OrderedScore
 (FaithfulNonnegDiagonal) and this seat's Def_APFPaper5_K1_MarkTable (tableForm), both in this tree.
 This seat's Thm_APFPaper6_the_mark_world_meets_K1_on_its_own_records_and_the_turn_is_a_hold.
status: PROVED of a SUPPLIED world. No declared input is consumed. The table is a table of WEIGHTS OF
 WHAT IS HELD. It is not a count of records and not K1's score, except on the two sides of one mark,
 where the two agree.
consumes_inputs: none.
statement:
 - (the_weights_after_a_making) after a making: all the weight is on the side gained and none on the
   other; after one turn, and after two, each side of the mark reached carries half.
 - (the_weight_on_a_side_is_the_table_times_the_weight) the same, said with the table.
 - (the_table_of_weights_as_squares, the_table_of_weights_is_never_below_nought) the table's form is
   half the squares of the three differences between a mark's two sides, and half the square of the
   total.
 - (a_combination_that_weighs_nothing, the_six_headings_are_not_a_counted_family) one mark's two sides
   set against another's weigh nothing, so K1's faithful clause fails of the six headings together.
 - (on_one_mark_the_table_of_weights_is_K1s_score) on the two sides of one mark the table is K1's
   score.
not claimed: that a weight is how often a side is gained. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights
import Theorems.Thm_APFPaper6_the_mark_world_meets_K1_on_its_own_records_and_the_turn_is_a_hold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- After a making: all the weight is on the side gained and none on the other; after one turn, and
after two, each side of the mark reached carries half. -/
theorem the_weights_after_a_making (s t : Bool) (q : Num4) :
    weight (partOn s (partOn s q)) = weight (partOn s q) ∧
      weight (partOn (!s) (partOn s q)) = 0 ∧
      2 * weight (partOn t (relay (partOn s q))) = weight (relay (partOn s q)) ∧
      2 * weight (partOn t (relay (relay (partOn s q)))) = weight (relay (relay (partOn s q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases s <;> cases t <;>
    simp only [partOn, relay, weight, Bool.not_true, Bool.not_false] <;> ring

/-- The weight on a side, after a making and no turn, one turn or two, is the table's entry times the
whole weight. -/
theorem the_weight_on_a_side_is_the_table_times_the_weight (s t : Bool) (j : Fin 3) (q : Num4) :
    ((weight (partOn t (turned j (partOn s q))) : ℤ) : ℝ) =
      headingTable (0, s) (j, t) * ((weight (turned j (partOn s q)) : ℤ) : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := the_weights_after_a_making s t q
  obtain ⟨h1', h2', _, _⟩ := the_weights_after_a_making s (!t) q
  rcases every_mark_counted_from_here j with rfl | rfl | rfl
  · by_cases hst : s = t
    · subst hst
      have e : headingTable (0, s) (0, s) = 1 := by simp [headingTable]
      rw [e, one_mul]
      exact congrArg (fun n : ℤ => (n : ℝ)) h1
    · have e : headingTable (0, s) (0, t) = 0 := by simp [headingTable, hst]
      have ht : t = !s := by cases s <;> cases t <;> simp_all
      rw [e, zero_mul, ht]
      show ((weight (partOn (!s) (partOn s q)) : ℤ) : ℝ) = 0
      rw [h2]
      exact Int.cast_zero
  · have e : headingTable (0, s) (1, t) = 1 / 2 := by simp [headingTable]
    rw [e]
    have h3' : (2 : ℝ) * ((weight (partOn t (relay (partOn s q))) : ℤ) : ℝ) =
        ((weight (relay (partOn s q)) : ℤ) : ℝ) := by exact_mod_cast h3
    show ((weight (partOn t (relay (partOn s q))) : ℤ) : ℝ) =
      1 / 2 * ((weight (relay (partOn s q)) : ℤ) : ℝ)
    linarith
  · have e : headingTable (0, s) (2, t) = 1 / 2 := by simp [headingTable]
    rw [e]
    have h4' : (2 : ℝ) * ((weight (partOn t (relay (relay (partOn s q)))) : ℤ) : ℝ) =
        ((weight (relay (relay (partOn s q))) : ℤ) : ℝ) := by exact_mod_cast h4
    show ((weight (partOn t (relay (relay (partOn s q)))) : ℤ) : ℝ) =
      1 / 2 * ((weight (relay (relay (partOn s q))) : ℤ) : ℝ)
    linarith

/-- The table's form: half the squares of the three differences between a mark's two sides, and half
the square of the total. -/
theorem the_table_of_weights_as_squares (x : Fin 3 × Bool → ℝ) :
    APFPaper5.K1.tableForm headingTable x x =
      1 / 2 * ((x (0, true) - x (0, false)) ^ 2 + (x (1, true) - x (1, false)) ^ 2 +
        (x (2, true) - x (2, false)) ^ 2) +
      1 / 2 * (x (0, true) + x (0, false) + x (1, true) + x (1, false) + x (2, true) +
        x (2, false)) ^ 2 := by
  simp only [APFPaper5.K1.tableForm, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  simp [headingTable]
  ring

/-- The table of weights is never below nought. -/
theorem the_table_of_weights_is_never_below_nought (x : Fin 3 × Bool → ℝ) :
    0 ≤ APFPaper5.K1.tableForm headingTable x x := by
  rw [the_table_of_weights_as_squares]
  positivity

/-- A combination that weighs nothing: the two sides of the first mark set against the two sides of
the second. -/
theorem a_combination_that_weighs_nothing :
    APFPaper5.K1.tableForm headingTable
      (fun i : Fin 3 × Bool => if i.1 = 0 then (1 : ℝ) else if i.1 = 1 then -1 else 0)
      (fun i : Fin 3 × Bool => if i.1 = 0 then (1 : ℝ) else if i.1 = 1 then -1 else 0) = 0 := by
  rw [the_table_of_weights_as_squares]
  simp

/-- So the six headings are not a counted family: K1's faithful clause fails of them together. -/
theorem the_six_headings_are_not_a_counted_family :
    ¬ APFPaper5.K1.FaithfulNonnegDiagonal (APFPaper5.K1.tableForm headingTable)
      (LinearEquiv.refl ℝ (Fin 3 × Bool → ℝ)) := by
  rintro ⟨_, hz⟩
  have h := hz (fun i : Fin 3 × Bool => if i.1 = 0 then (1 : ℝ) else if i.1 = 1 then -1 else 0)
    a_combination_that_weighs_nothing
  have h1 := congrFun h (0, true)
  simp at h1

/-- On the two sides of one mark the table of weights is K1's score. -/
theorem on_one_mark_the_table_of_weights_is_K1s_score (k : Fin 3) (i j : Bool) :
    headingTable (k, i) (k, j) = sideScore k i j := by
  rw [the_score_of_the_two_sides_of_a_mark]
  by_cases hij : i = j
  · subst hij
    simp [headingTable]
  · simp [headingTable, hij]

end APFPaper6.MarkWorld
