/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_long_waves_under_the_kept_rule_with_three_directions
title: With three directions, the long waves of pass 65 are patterns of the kept rule, reversed and tripled each record; the kept table multiplies every pair number and weight of patterns by nine; a ramp of a long wave is carried at exactly a third of a hop a record
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWavesKept3; Def_APFPaper6_TheKeptRule3 (pass 67);
 Thm_APFPaper6_the_stripe_law_with_three_directions (pass 65), whose stripe law is used. The author's
 "dig in here as proposed" of 2026-11-19 11:41 HST, after his ruling of 11:32 HST.
consumes_inputs: none.
statement: (the_kept_table3_is_the_corners_reversed) the table written out here is the one whose corners
 carry the numbers of pass 67. (the_kept_table3_from_the_filed_one) it is twice the pattern less the
 table of pass 61 on it. (the_kept_table3_reverses_and_triples_the_waves) it multiplies every long wave
 of pass 65 by minus three. (what_the_filed_table_reversed_the_kept_table_triples) a pattern the table
 of pass 61 reversed it multiplies by three. (the_stripe_law3_is_of_the_kept_rules_patterns) so the
 stripe law of pass 65 is a law of patterns of the kept rule.
 (the_kept_table3_keeps_every_pair_number, the_kept_table3_keeps_the_weight) for any two patterns of six
 numbers the kept table multiplies the pair number by nine, and the weight of any pattern by nine.
 (a_ramp3_is_carried_under_the_kept_rule) one record of the kept rule on a ramp at every place gives the
 ramp with its level lowered by twice the sum of the four squares, times minus three.
 (a_ramp3K_lowered_is_the_ramp_moved_along_its_direction) a ramp lowered by six times that sum squared is
 the ramp moved one whole direction along. So a ramp moves a length of that sum in three times as many
 records: a third of a hop a record.
reading: the long-wave results of pass 65 carry over to the rule kept by the ruling of 11:32 HST, with
 minus three in the place of five. The patterns the first rule let die away are now tripled each record
 and keep their size against the waves.
not_claimed: a wave of a set length; anything about the patterns that are tripled beyond that they are
 (their speeds are by machine only and depend on direction); that a number has four whole parts.
-/
import Definitions.Def_APFPaper6_LongWavesKept3
import Theorems.Thm_APFPaper6_the_stripe_law_with_three_directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_kept_table3_is_the_corners_reversed (x : Headings6) :
    (tableStep3K x).px = plus5 x.px (qmul (cornerNumK Heading.py Heading.px) x.py)
        (qmul (cornerNumK Heading.my Heading.px) x.my) (qmul (cornerNumK Heading.pz Heading.px) x.pz)
        (qmul (cornerNumK Heading.mz Heading.px) x.mz) ∧
      (tableStep3K x).mx = plus5 x.mx (qmul (cornerNumK Heading.py Heading.mx) x.py)
        (qmul (cornerNumK Heading.my Heading.mx) x.my) (qmul (cornerNumK Heading.pz Heading.mx) x.pz)
        (qmul (cornerNumK Heading.mz Heading.mx) x.mz) ∧
      (tableStep3K x).py = plus5 x.py (qmul (cornerNumK Heading.px Heading.py) x.px)
        (qmul (cornerNumK Heading.mx Heading.py) x.mx) (qmul (cornerNumK Heading.pz Heading.py) x.pz)
        (qmul (cornerNumK Heading.mz Heading.py) x.mz) ∧
      (tableStep3K x).my = plus5 x.my (qmul (cornerNumK Heading.px Heading.my) x.px)
        (qmul (cornerNumK Heading.mx Heading.my) x.mx) (qmul (cornerNumK Heading.pz Heading.my) x.pz)
        (qmul (cornerNumK Heading.mz Heading.my) x.mz) ∧
      (tableStep3K x).pz = plus5 x.pz (qmul (cornerNumK Heading.px Heading.pz) x.px)
        (qmul (cornerNumK Heading.mx Heading.pz) x.mx) (qmul (cornerNumK Heading.py Heading.pz) x.py)
        (qmul (cornerNumK Heading.my Heading.pz) x.my) ∧
      (tableStep3K x).mz = plus5 x.mz (qmul (cornerNumK Heading.px Heading.mz) x.px)
        (qmul (cornerNumK Heading.mx Heading.mz) x.mx) (qmul (cornerNumK Heading.py Heading.mz) x.py)
        (qmul (cornerNumK Heading.my Heading.mz) x.my) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tableStep3K, cornerNumK, cornerNumR, headVec, dot, cross, along]

theorem the_kept_table3_from_the_filed_one (x : Headings6) :
    tableStep3K x = h6add (h6scale 2 x) (h6scale (-1) (tableStep3 x)) := by
  ext <;> simp only [tableStep3K, tableStep3, plus5, qmul, h6scale, nscale, h6add, nadd] <;> ring

theorem the_kept_table3_reverses_and_triples_the_waves (a b c d : ℤ) :
    tableStep3K (wave3 a b c d) = h6scale (-3) (wave3 a b c d) := by
  ext <;> simp only [tableStep3K, plus5, qmul, wave3, h6scale, nscale] <;> ring

theorem what_the_filed_table_reversed_the_kept_table_triples (x : Headings6)
    (hx : tableStep3 x = h6scale (-1) x) : tableStep3K x = h6scale 3 x := by
  rw [the_kept_table3_from_the_filed_one, hx]
  ext <;> simp only [h6scale, nscale, h6add, nadd] <;> ring

theorem the_stripe_law3_is_of_the_kept_rules_patterns (a b c d e f g h : ℤ) :
    tableStep3K (wave3 a b c d) = h6scale (-3) (wave3 a b c d) ∧
      tableStep3K (wave3 e f g h) = h6scale (-3) (wave3 e f g h) ∧
      2 * ((h6pair (wave3 a b c d) (wave3 e f g h)).r ^ 2 +
            (h6pair (wave3 a b c d) (wave3 e f g h)).x ^ 2) =
        h6weight (wave3 a b c d) * h6weight (wave3 e f g h) +
          9 * dot (h6flow (wave3 a b c d)) (h6flow (wave3 e f g h)) :=
  ⟨the_kept_table3_reverses_and_triples_the_waves a b c d,
    the_kept_table3_reverses_and_triples_the_waves e f g h, the_stripe_law3 a b c d e f g h⟩

theorem a_ramp3_is_carried_under_the_kept_rule (a b c d β : ℤ) (x : V3) :
    fieldStep3K (ramp3K a b c d β) x =
      h6scale (-3) (ramp3K a b c d (β - 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) x) := by
  ext <;>
    simp only [fieldStep3K, ramp3K, tableStep3K, plus5, qmul, wave3, waveDir3, dot, h6scale, nscale,
      h6add, nadd, headingTimes3] <;>
    ring

theorem a_ramp3K_lowered_is_the_ramp_moved_along_its_direction (a b c d β : ℤ) (x : V3) :
    ramp3K a b c d (β - 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) x =
      ramp3K a b c d β ⟨x.x - (waveDir3 a b c d).x, x.y - (waveDir3 a b c d).y,
        x.z - (waveDir3 a b c d).z⟩ := by
  ext <;>
    simp only [ramp3K, wave3, waveDir3, dot, h6scale, nscale, h6add, nadd, headingTimes3] <;>
    ring

theorem the_kept_table3_keeps_every_pair_number (x y : Headings6) :
    h6pair (tableStep3K x) (tableStep3K y) = nscale 9 (h6pair x y) := by
  simp only [h6pair, tableStep3K, plus5, qmul, qconj, nadd, nscale]
  congr 1 <;> ring

theorem the_kept_table3_keeps_the_weight (x : Headings6) :
    h6weight (tableStep3K x) = 9 * h6weight x := by
  simp only [h6weight, weight, tableStep3K, plus5, qmul]
  ring

end APFPaper6.TurnRule3
