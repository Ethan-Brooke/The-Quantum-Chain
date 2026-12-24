/-
name: APFSEO_On_three_records_with_their_own_prices_no_choice_of_requests_on_the_two_sides_gives_four_scores_that_stand_apart
title: On three records with their own prices no choice of requests on the two sides gives four scores that stand apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. no_four_real: with any real weights on each side.
 2. no_four_continuation_scores: with any sets of requests, read as what is saved in a row.
note: So Void's three records cannot do what the four references do. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_Four_preparations_told_apart_by_four_tests_in_equal_and_separate_scores_need_at_least_four_records_whatever_real_table_stands_between
import Theorems.Thm_APFVoid_on_the_original_family_K1s_table_is_the_saving_when_two_requests_are_served_in_a_row_and_it_can_be_read_from_which_trials_still_fit
import Definitions.Def_APFSEO_FourTestsThatScoreFourPreparationsApart
import Definitions.Def_APFVoid_TwoRequestsServedInARowAndWhatIsSaved

set_option autoImplicit false

namespace VoidCheck

open ProbeBound Astra.JointRequestK1 Astra.FamilyNecessity310 APFPaper5.K1

/-- Even arbitrary signed real recodings on the two sides fail on these three keys. -/
theorem no_four_real (ε s : ℝ) (hs : s ≠ 0) (x y : Fin 4 → Index → ℝ) :
    ¬ Separated (fun i j => tableForm (table ε) (x i) (y j)) s := by
  intro h
  have bad := table_bound (table ε) x y s hs h
  change 4 ≤ Fintype.card (Fin 3) at bad
  rw [Fintype.card_fin] at bad
  exact (by decide : ¬ (4 : ℕ) ≤ 3) bad

/-- The actual fixed-capacity continuation-price readbacks on both sides.
    S and T range over arbitrary assignments of the eight named requests. -/
theorem no_four_continuation_scores (ε s : ℝ) (hs : s ≠ 0)
    (S T : Fin 4 → Finset Index) :
    ¬ Separated (fun i j =>
      readPrice ε (request (S i)) + readPrice ε (request (T j)) -
        readPrice ε (serial (S i) (T j))) s := by
  intro h
  apply no_four_real ε s hs (fun i => indicator (S i)) (fun j => indicator (T j))
  intro i j
  dsimp only
  rw [← fromContinuations]
  exact h i j

end VoidCheck
