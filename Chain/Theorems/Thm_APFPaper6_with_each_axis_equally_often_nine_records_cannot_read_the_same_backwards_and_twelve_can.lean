/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_with_each_axis_equally_often_nine_records_cannot_read_the_same_backwards_and_twelve_can
title: A row of nine records that reads the same backwards does not take each of the three axes three times; and there is a row of twelve records, each axis four times, that reads the same backwards and is not there and back taken twice
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 16:55 HST, to this seat's question "Shall I test next whether "each
 axis equally often" and "the shortest cycle" follow from what the papers already have?": "yes". A
 direction; no ruling. His ruling of 2026-11-20 16:48 HST, that a way taken backwards from a point
 between two records is again a way of the same rule from that point. Passes 126 and 127, which this
 file is read with.
consumes_inputs: none.
statement: the three axes are written as the three members of Fin 3.
 (a_row_of_nine_built_to_read_the_same_backwards_does_not_take_each_axis_three_times) for axes a, b,
 c, d, e: the row a b c d e d c b a does not hold each axis three times.
 (no_cycle_of_nine_records_takes_each_axis_three_times_and_reads_the_same_backwards) a row of nine
 axes that is the same read backwards does not hold each axis three times.
 (a_cycle_of_twelve_records_takes_each_axis_four_times_and_reads_the_same_backwards) the row first,
 second, third, first, second, third, third, second, first, third, second, first is the same read
 backwards, holds each axis four times, and its first six are not its last six.
reading: with his ruling and "each axis equally often", three records are too few (pass 127), six
 are there and back (pass 126), nine cannot be, and twelve can in a way that is not six taken twice.
 So "the shortest" is a condition of its own.
not_claimed: that an odd count is ruled out for every length: typed for three and nine, by hand
 beyond. That a cycle takes each axis equally often, or is the shortest that does: both are still
 put in by this seat. That the rule on file is the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem a_row_of_nine_built_to_read_the_same_backwards_does_not_take_each_axis_three_times :
    ∀ a b c d e : Fin 3, ¬ (∀ t : Fin 3, [a, b, c, d, e, d, c, b, a].count t = 3) := by
  decide +kernel

theorem no_cycle_of_nine_records_takes_each_axis_three_times_and_reads_the_same_backwards
    (a b c d e f g h i : Fin 3) (hr : [i, h, g, f, e, d, c, b, a] = [a, b, c, d, e, f, g, h, i]) :
    ¬ (∀ t : Fin 3, [a, b, c, d, e, f, g, h, i].count t = 3) := by
  simp only [List.cons.injEq, and_true] at hr
  obtain ⟨hi, hh, hg, hf, -⟩ := hr
  subst hi hh hg hf
  exact a_row_of_nine_built_to_read_the_same_backwards_does_not_take_each_axis_three_times i h g f e

theorem a_cycle_of_twelve_records_takes_each_axis_four_times_and_reads_the_same_backwards :
    ([0, 1, 2, 0, 1, 2, 2, 1, 0, 2, 1, 0] : List (Fin 3)).reverse = [0, 1, 2, 0, 1, 2, 2, 1, 0, 2, 1, 0] ∧
      (∀ t : Fin 3, ([0, 1, 2, 0, 1, 2, 2, 1, 0, 2, 1, 0] : List (Fin 3)).count t = 4) ∧
      ([0, 1, 2, 0, 1, 2] : List (Fin 3)) ≠ [2, 1, 0, 2, 1, 0] := by
  decide +kernel

end APFPaper6.TurnRule3
