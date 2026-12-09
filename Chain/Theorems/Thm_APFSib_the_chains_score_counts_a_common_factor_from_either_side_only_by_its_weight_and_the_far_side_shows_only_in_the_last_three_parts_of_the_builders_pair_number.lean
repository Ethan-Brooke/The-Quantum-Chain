/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_the_chains_score_counts_a_common_factor_from_either_side_only_by_its_weight_and_the_far_side_shows_only_in_the_last_three_parts_of_the_builders_pair_number
title: A correction to this seat's file of 06:59. The chain's count where ways meet is the tally's own score,
 which is the first part of the builder's pair number; and it counts a common factor from either side only
 by its weight. The far side shows only in the last three parts of the pair number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 07:07 Pacific: "Proceed", to the index, version
 16. Reading that page whole before filing it, this seat found its item 7: the count where ways meet is the
 overlap up to its scale, by rulings. The file and page of 06:59 had named only the builder's weight and
 pair number as what is counted, and had read "a common factor from the far side is counted" off the pair
 number. A direction to index; no ruling. This file is the correction, typed.
 ON FILE, imported and not changed. This seat's file of 1 December (APFSib.TallyThm): the score of two
 tallies of unit ways, summed over pairs, is the product of their numbers part by part; with itself it is
 the weight; the number is all that the score can tell.
 ON FILE, named and not repeated. This seat's file of 06:59 today, whose statements stand as typed: the
 pair number of two numbers each times one number from the near side is their pair number times that
 number's weight (statement 1), and from the far side it has that number on both sides of it (statement
 2). Records 110 and 113: the count where ways meet is the overlap up to its scale; the chain's end needs
 only the sign and the common knock.
 Searched for and not found on file: the score, or the first part of a pair number, under a common factor
 from the far side.
status: PROVED. Arithmetic on the grid's numbers and the tally's score. No definition is added.
statement: in words. The pair number of two numbers is the mirror of the first times the second.
 1. THE FIRST PART OF THE PAIR NUMBER IS THE PRODUCT PART BY PART.
 2. FROM EITHER SIDE, THE FIRST PART COUNTS A COMMON FACTOR ONLY BY ITS WEIGHT.
 3. THE SCORE OF TWO TALLIES IS THE FIRST PART OF THE PAIR NUMBER OF THEIR NUMBERS.
 4. SO THE CHAIN'S SCORE COUNTS A COMMON FACTOR FROM EITHER SIDE ONLY BY ITS WEIGHT: the first part of the
    pair number of two tallies' numbers, each times one number from the near side or each from the far
    side, is that number's weight times the tallies' score.
note: What it corrects. The page of 06:59 said that a common factor from the far side is counted, and that
 this is why the side of a link's number matters. By the chain's own count that is wrong: the score does
 not count a common factor from either side but by its weight. What is true is narrower: the builder's pair
 number, which has four parts, shows a common factor from the far side in its last three parts, and the
 chain's end does not use those. The conclusion of 06:59 stands, and more widely: the eighth turn each round
 is not counted by the score. WHAT IT DOES NOT SHOW. Anything of a factor that is not common: a link's
 number that differs from hop to hop, or a loop's turn. That nothing else sees a common factor. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell
import Definitions.Def_APFPaper6_PairsOfWays3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheScoreCountsOnlyTheWeight

open APFPaper6.TurnRule3 APFSib.UnitWays APFSib.Score

/-- **1. The first part of the pair number is the product part by part.** -/
theorem the_first_part_of_the_pair_number_of_two_numbers_is_their_product_part_by_part (x y : Num4) :
    (qmul (qconj x) y).r = x.r * y.r + x.x * y.x + x.y * y.y + x.z * y.z := by
  simp only [qmul, qconj]
  ring

/-- **2. From either side, the first part counts a common factor only by its weight.** -/
theorem the_first_part_of_the_pair_number_counts_a_common_factor_from_either_side_only_by_its_weight
    (c x y : Num4) :
    (qmul (qconj (qmul c x)) (qmul c y)).r = weight c * (qmul (qconj x) y).r ∧
      (qmul (qconj (qmul x c)) (qmul y c)).r = weight c * (qmul (qconj x) y).r := by
  refine ⟨?_, ?_⟩
  · simp only [qmul, qconj, weight]
    ring
  · simp only [qmul, qconj, weight]
    ring

/-- **3. The score of two tallies is the first part of the pair number of their numbers.** -/
theorem the_score_of_two_tallies_is_the_first_part_of_the_pair_number_of_their_numbers
    (n n' : Tally) :
    scoreT n n' = (qmul (qconj (numT n)) (numT n')).r := by
  rw [APFSib.TallyThm.the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part,
    the_first_part_of_the_pair_number_of_two_numbers_is_their_product_part_by_part]

/-- **4. So the chain's score counts a common factor from either side only by its weight.** -/
theorem the_chains_score_counts_a_common_factor_from_either_side_only_by_its_weight
    (c : Num4) (n n' : Tally) :
    (qmul (qconj (qmul c (numT n))) (qmul c (numT n'))).r = weight c * scoreT n n' ∧
      (qmul (qconj (qmul (numT n) c)) (qmul (numT n') c)).r = weight c * scoreT n n' := by
  rw [the_score_of_two_tallies_is_the_first_part_of_the_pair_number_of_their_numbers]
  exact the_first_part_of_the_pair_number_counts_a_common_factor_from_either_side_only_by_its_weight
    c (numT n) (numT n')

end APFSib.TheScoreCountsOnlyTheWeight
