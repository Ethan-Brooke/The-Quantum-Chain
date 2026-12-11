/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_two_counts_at_a_place
title: With three directions, for a pattern on the two headings of one axis the count by headings and the weight of the place's total are the same; for a long wave on all six headings the weight of the total is three times the count by headings
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWaves3 (pass 65: the weight and the total of a pattern, the long waves);
 Def_APFPaper6_TurnRule3 (pass 61). The author's "Keep going and tee this up for me" of 2026-11-19 13:24
 HST. Typed for TEE_UP_what_is_held_at_a_place_one_two_part_number_or_six_2026-11-19.
consumes_inputs: none.
statement: (on_one_axis_the_two_counts_agree) a pattern with the number (a, b, 0, 0) at the heading px and
 (0, 0, c, d) at mx, nothing elsewhere, has a weight equal to the weight of the total of its numbers.
 (for_a_long_wave_the_total_weighs_three_times_the_count_by_headings) the weight of the total of the six
 numbers of wave3 a b c d is three times the weight of that pattern.
reading: where only the two headings of one axis are in play, counting ways heading by heading and
 counting the number at the place are one count. Where all six headings are in play they are not.
not_claimed: which count is the right one; that only one axis is in play at a record; the other axes.
-/
import Definitions.Def_APFPaper6_LongWaves3
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem on_one_axis_the_two_counts_agree (a b c d : ℤ) :
    h6weight (⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : Headings6) =
      weight (h6sum ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩) := by
  simp only [h6weight, weight, h6sum, nadd]; ring

theorem for_a_long_wave_the_total_weighs_three_times_the_count_by_headings (a b c d : ℤ) :
    weight (h6sum (wave3 a b c d)) = 3 * h6weight (wave3 a b c d) := by
  simp only [h6weight, weight, h6sum, nadd, wave3]; ring

end APFPaper6.TurnRule3
