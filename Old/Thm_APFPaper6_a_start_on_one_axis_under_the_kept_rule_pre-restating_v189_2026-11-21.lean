/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_start_on_one_axis_under_the_kept_rule
title: With three directions, a pattern on the two headings of one axis is, six times over, a long wave and a pattern that totals nothing; the kept table reverses and triples the first and triples the second; the first has one third of the weight and the second two thirds
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWavesKept3 (pass 68); Def_APFPaper6_LongWaves3 (pass 65). The author's "Good
 proceed" of 2026-11-19 12:53 HST, to this seat's "when I proceed on 'what is a start', I will put it as
 'what does a record fix, and what does it leave held'".
consumes_inputs: none.
statement: Let a pattern have the number (a, b, 0, 0) at the heading px, the number (0, 0, c, d) at mx,
 each in its plane of pass 65, and nothing at the other four headings.
 (six_times_a_start_on_one_axis) six times the pattern is the long wave wave3 a b c (-d) and a rest.
 (the_rest_of_a_start_on_one_axis_totals_nothing) the six numbers of the rest total nothing.
 (the_kept_table_triples_the_rest_of_a_start_on_one_axis) the kept table multiplies the rest by three; it
 multiplies the long wave by minus three (pass 68).
 (the_two_parts_of_a_start_on_one_axis_have_no_pair_number) the long wave and the rest have no pair
 number in the two parts that count. (the_shares_of_a_start_on_one_axis) the weight of the long wave is
 twelve times the weight of the pattern and the weight of the rest twenty-four times, of thirty-six: one
 third and two thirds. With c and d nothing this is a start at the one heading px.
reading: under the rule kept at 11:32 HST, a start that has a heading, or lies along one axis, is one
 third long wave and two thirds of the four patterns that are not round. A start is all long wave only
 if it is spread over the six headings as a long wave is.
not_claimed: the same for the other two axes (by the turns of the grid; not typed); what a record fixes;
 that a start has a heading; anything about the rules of passes 69 and 70, where by machine such a start
 is a third in each of three round pairs.
-/
import Definitions.Def_APFPaper6_LongWavesKept3
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem six_times_a_start_on_one_axis (a b c d : ℤ) :
    h6scale 6 (⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : Headings6) =
      h6add (wave3 a b c (-d))
        (h6add (h6scale 6 ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
          (h6scale (-1) (wave3 a b c (-d)))) := by
  ext <;> simp only [h6scale, nscale, h6add, nadd, wave3] <;> ring

theorem the_rest_of_a_start_on_one_axis_totals_nothing (a b c d : ℤ) :
    h6sum (h6add (h6scale 6 ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
      (h6scale (-1) (wave3 a b c (-d)))) = ⟨0, 0, 0, 0⟩ := by
  simp only [h6sum, h6scale, nscale, h6add, nadd, wave3]
  congr 1 <;> ring

theorem the_kept_table_triples_the_rest_of_a_start_on_one_axis (a b c d : ℤ) :
    tableStep3K (h6add (h6scale 6 ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
      (h6scale (-1) (wave3 a b c (-d)))) =
      h6scale 3 (h6add (h6scale 6 ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
        (h6scale (-1) (wave3 a b c (-d)))) := by
  ext <;> simp only [tableStep3K, plus5, qmul, h6scale, nscale, h6add, nadd, wave3] <;> ring

theorem the_two_parts_of_a_start_on_one_axis_have_no_pair_number (a b c d : ℤ) :
    (h6pair (wave3 a b c (-d))
      (h6add (h6scale 6 ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
        (h6scale (-1) (wave3 a b c (-d))))).r = 0 ∧
    (h6pair (wave3 a b c (-d))
      (h6add (h6scale 6 ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
        (h6scale (-1) (wave3 a b c (-d))))).x = 0 := by
  constructor <;> simp only [h6pair, qmul, qconj, h6scale, nscale, h6add, nadd, wave3] <;> ring

theorem the_shares_of_a_start_on_one_axis (a b c d : ℤ) :
    h6weight (wave3 a b c (-d)) =
        12 * h6weight ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ ∧
      h6weight (h6add (h6scale 6 ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
        (h6scale (-1) (wave3 a b c (-d)))) =
        24 * h6weight ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  constructor <;> simp only [h6weight, weight, h6scale, nscale, h6add, nadd, wave3] <;> ring

end APFPaper6.TurnRule3
