/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_way_taken_backwards_from_between_two_records_is_a_way_of_the_same_rule_and_how_long_a_cycle_has_to_be
title: Under the rule now on file a way through one cycle, taken backwards from the point between the two records along the first axis, is a way through one cycle from that point, ends where the first began and carries the mirror of its number; the order on file reads the same backwards from two points three records apart and from no other; and a cycle that takes every axis and reads the same backwards from between two records has five records with one axis taken once, or more
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 16:48 HST, to this seat's question "Taken backwards from a point between
 two records, is a way again a way of the same rule from that point?": "yes". A ruling, recorded in
 RULING_a_way_taken_backwards_from_a_point_between_two_records_is_again_a_way_of_the_same_rule_from_that_point_2026-11-20.
 Thm_APFPaper6_an_order_of_six_records_two_along_each_axis_that_reads_the_same_backwards_from_between_two_records_is_there_and_back
 (pass 126), which this file is read with. Def_APFPaper6_TotalsOverWaysByEndHeading3 (pass 119), whose
 roundNum is the number of a way through one round of the rule on file by its signs.
consumes_inputs: none.
statement: the three axes are written as the three members of Fin 3 in the first five theorems.
 (no_cycle_of_three_records_that_takes_every_axis_reads_the_same_backwards) and
 (no_cycle_of_four_records_that_takes_every_axis_reads_the_same_backwards) a row of three or of four
 axes that is the same read backwards does not hold every axis.
 (a_cycle_of_five_records_that_takes_every_axis_and_reads_the_same_backwards_takes_one_axis_once) a
 row of five axes that is the same read backwards and holds every axis is one axis, a second, the
 third, the second, the first, three different axes.
 (no_cycle_of_three_records_takes_each_axis_once_and_reads_the_same_backwards) the case of three
 said of a row with each axis once.
 (there_and_back_reads_the_same_backwards_from_two_points_three_records_apart_and_from_no_other) for
 three different axes a, b, c: the row a b c c b a begun at its second, third, fifth or sixth place
 is not the same read backwards, and begun at its fourth place it is.
 (a_way_through_one_cycle_taken_backwards_ends_where_the_way_began) on the grid world's own data:
 from a place, six hops along the first, second, third, third, second and first axis with any
 signs, and then six hops along the first, second, third, third, second and first axis with those
 signs reversed and in the reverse order, end at the place.
 (a_way_through_one_cycle_taken_backwards_carries_the_mirror_of_the_ways_number) the number of the
 way through one round with its signs reversed and in the reverse order is the mirror of the number
 of the way.
 (a_way_through_one_cycle_and_the_same_way_taken_backwards_multiply_to_sixteen) the two numbers
 multiply to sixteen, with no other part.
reading: the author's yes asks that the cycle read the same backwards from some point between two
 records. In the order on file there are two such points, the middles of the two straight-on runs.
 A way from one of them, taken backwards, takes the same axes in the same order, so it is a way of
 the same rule from that point; it ends where the first began, and its number is the mirror of the
 first's, so the two multiply to a plain number. Read of every point between two records the yes
 could be met by no order: the fifth theorem.
not_claimed: that a cycle has six records, or takes each axis equally often: with neither, five
 records are enough, one axis taken once. That a cycle is the shortest. Which axis is the middle
 one. That the way taken backwards is a way of the same rule in any sense beyond: the same axes in
 the same order from the same point, with the corners the rule on file has there. That the rule on
 file is the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_TotalsOverWaysByEndHeading3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem no_cycle_of_three_records_that_takes_every_axis_reads_the_same_backwards :
    ∀ a b c : Fin 3, [c, b, a] = [a, b, c] → ¬ (∀ t : Fin 3, t ∈ [a, b, c]) := by
  decide +kernel

theorem no_cycle_of_four_records_that_takes_every_axis_reads_the_same_backwards :
    ∀ a b c d : Fin 3, [d, c, b, a] = [a, b, c, d] → ¬ (∀ t : Fin 3, t ∈ [a, b, c, d]) := by
  decide +kernel

theorem a_cycle_of_five_records_that_takes_every_axis_and_reads_the_same_backwards_takes_one_axis_once :
    ∀ a b c d e : Fin 3, [e, d, c, b, a] = [a, b, c, d, e] → (∀ t : Fin 3, t ∈ [a, b, c, d, e]) →
      d = b ∧ e = a ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  decide +kernel

theorem no_cycle_of_three_records_takes_each_axis_once_and_reads_the_same_backwards :
    ∀ a b c : Fin 3, (∀ t : Fin 3, [a, b, c].count t = 1) → [c, b, a] ≠ [a, b, c] := by
  decide +kernel

theorem there_and_back_reads_the_same_backwards_from_two_points_three_records_apart_and_from_no_other :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      [a, a, b, c, c, b] ≠ [b, c, c, b, a, a] ∧ [b, a, a, b, c, c] ≠ [c, c, b, a, a, b] ∧
        [c, b, a, a, b, c] = [c, b, a, a, b, c] ∧ [b, c, c, b, a, a] ≠ [a, a, b, c, c, b] ∧
        [c, c, b, a, a, b] ≠ [b, a, a, b, c, c] := by
  decide +kernel

theorem a_way_through_one_cycle_taken_backwards_ends_where_the_way_began
    (a : V3) (s0 s1 s2 s4 s5 : Bool) :
    stepTo3 (stepTo3 (stepTo3 (stepTo3 (stepTo3 (stepTo3
        (stepTo3 (stepTo3 (stepTo3 (stepTo3 (stepTo3 (stepTo3 a (headX s0)) (headY s1)) (headZ s2))
          (headZ s2)) (headY s4)) (headX s5))
        (headX (!s5))) (headY (!s4))) (headZ (!s2))) (headZ (!s2))) (headY (!s1))) (headX (!s0)) = a := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s4 <;> cases s5 <;>
    (ext <;> simp [stepTo3, headX, headY, headZ, headVec])

theorem a_way_through_one_cycle_taken_backwards_carries_the_mirror_of_the_ways_number
    (s0 s1 s2 s4 s5 : Bool) :
    roundNum (!s5) (!s4) (!s2) (!s1) (!s0) = qconj (roundNum s0 s1 s2 s4 s5) := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s4 <;> cases s5 <;> (ext <;> decide +kernel)

theorem a_way_through_one_cycle_and_the_same_way_taken_backwards_multiply_to_sixteen
    (s0 s1 s2 s4 s5 : Bool) :
    qmul (roundNum (!s5) (!s4) (!s2) (!s1) (!s0)) (roundNum s0 s1 s2 s4 s5) = ⟨16, 0, 0, 0⟩ := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s4 <;> cases s5 <;> (ext <;> decide +kernel)

end APFPaper6.TurnRule3
