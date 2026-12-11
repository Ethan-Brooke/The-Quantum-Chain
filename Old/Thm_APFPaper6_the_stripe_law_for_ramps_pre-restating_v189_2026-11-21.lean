/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_stripe_law_for_ramps
title: The stripe law for a wave taken to the first order: the first correction changes no pair number and no weight; for two ramps the pair number and the weights are the long-wave ones times known factors, and the shortfall from the long-wave law is a known remainder of the second order
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_RampsOfWaves; Thm_APFPaper6_the_stripe_law and
 Thm_APFPaper6_the_stripe_law_with_three_directions (pass 65). The author's "Get the missing piece into
 lean" of 2026-11-19 10:22 HST. The factors were found by machine and are proved here.
consumes_inputs: none.
statement: with two directions. (ramp_is_a_level_of_the_wave_and_a_fixed_correction) a ramp at a place is
 its level times the wave, and the correction. (the_table_is_the_same_on_either_side_of_a_pair_number)
 the table applied to the first of two patterns gives the pair number the table applied to the second
 gives. (top_and_bottom_patterns_have_no_pair_number) so a pattern the table multiplies by three and one
 it reverses have no pair number. (the_correction_of_a_ramp_is_a_bottom_pattern,
 the_correction_has_no_pair_number_with_a_wave) the correction is reversed by the table, and has no pair
 number with any wave. (pair_number_of_two_corrections) two corrections have the waves' pair number times
 nine times (twice the product of the two directions, less the product of their lengths).
 (pair_number_of_two_patterns_each_with_a_correction, pair_number_of_two_ramps) so two ramps at one place
 have the waves' pair number times (level times level, and that nine-fold term).
 (weight_is_the_pair_number_of_a_pattern_with_itself, weight_of_a_ramp) a ramp weighs the wave's weight
 times (its level squared and nine times its direction's length squared). (the_stripe_law_for_ramps)
 twice the square of the ramps' pair number is that factor squared times the right-hand side of the
 long-wave law. (the_shortfall_of_two_ramps, the_shortfall_of_two_ramps_of_one_steepness) the product of
 the two weight factors less the square of the pair-number factor, written out; for ramps equally steep it
 is thirty-six times (the product of the lengths less the product of the directions) times a quantity
 that grows as the level squared. With three directions the same theorems, named with 3, with 25 and
 three times the product of the directions in place of 9 and twice, 50 in the weight, and the two parts
 of the pair number.
reading: for ramps equally steep, with level m times the direction's length, the strength of the stripes
 is the long-wave strength times (1 less 36 times the square of the sine of half the angle, over m
 squared and 9); with three directions (1 less 150 times that square, over m squared and 50). So the
 shortfall is of the second order in hops for each wave length and is nothing along one line.
not_claimed: a wave of a set length with its full rise and fall (not written in whole numbers; by machine
 its shortfall agrees with the ramps' to four figures with two directions, and to a few parts in a
 hundred of the shortfall with three); that what is counted where ways meet is the weight (not ruled);
 that this is the ledger's rule; the speed of light.
-/
import Definitions.Def_APFPaper6_RampsOfWaves
import Theorems.Thm_APFPaper6_the_stripe_law
import Theorems.Thm_APFPaper6_the_stripe_law_with_three_directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFPaper6.TurnRule

theorem ramp_is_a_level_of_the_wave_and_a_fixed_correction (a b β : ℤ) (x : ℤ × ℤ) :
    ramp a b β x = hadd (hscale (rampLevel a b β x) (wave a b)) (rampCorr a b) := by
  ext <;> simp only [ramp, rampLevel, rampCorr, hadd, hscale, headingTimes, wave, waveDir] <;> ring

theorem the_table_is_the_same_on_either_side_of_a_pair_number (x y : Headings) :
    hpair (tableStep (1, 1) x) y = hpair x (tableStep (1, 1) y) := by
  simp only [hpair, tableStep, gmul, gconj, Prod.mk.injEq]; constructor <;> ring

theorem pair_number_of_two_patterns_each_with_a_correction (s t : ℤ) (x y z w : Headings) :
    hpair (hadd (hscale s x) y) (hadd (hscale t z) w) =
        (s * t * (hpair x z).1 + s * (hpair x w).1 + t * (hpair y z).1 + (hpair y w).1,
          s * t * (hpair x z).2 + s * (hpair x w).2 + t * (hpair y z).2 + (hpair y w).2) := by
  simp only [hpair, hadd, hscale, gmul, gconj, Prod.mk.injEq]; constructor <;> ring

theorem top_and_bottom_patterns_have_no_pair_number (x y : Headings)
    (hx : tableStep (1, 1) x = hscale 3 x) (hy : tableStep (1, 1) y = hscale (-1) y) :
    hpair x y = (0, 0) := by
  have h := the_table_is_the_same_on_either_side_of_a_pair_number x y
  rw [hx, hy] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [hpair, hscale, gmul, gconj] at h1 h2
  have e1 : (hpair x y).1 = 0 := by simp only [hpair, gmul, gconj]; linarith
  have e2 : (hpair x y).2 = 0 := by simp only [hpair, gmul, gconj]; linarith
  exact Prod.ext e1 e2

theorem the_correction_of_a_ramp_is_a_bottom_pattern (a b : ℤ) :
    tableStep (1, 1) (rampCorr a b) = hscale (-1) (rampCorr a b) := by
  ext <;> simp only [tableStep, rampCorr, hadd, hscale, headingTimes, wave, waveDir, gmul] <;> ring

theorem the_correction_has_no_pair_number_with_a_wave (a b c d : ℤ) :
    hpair (wave c d) (rampCorr a b) = (0, 0) ∧ hpair (rampCorr a b) (wave c d) = (0, 0) := by
  constructor
  · exact top_and_bottom_patterns_have_no_pair_number _ _ (waves_are_top_patterns c d)
      (the_correction_of_a_ramp_is_a_bottom_pattern a b)
  · simp only [hpair, rampCorr, hadd, hscale, headingTimes, wave, waveDir, gmul, gconj, Prod.mk.injEq]
    constructor <;> ring

theorem pair_number_of_two_corrections (a b c d : ℤ) :
    hpair (rampCorr a b) (rampCorr c d) =
      (9 * (2 * dot2 (waveDir a b) (waveDir c d) - (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) *
          (hpair (wave a b) (wave c d)).1, 0) := by
  rw [pair_number_of_two_waves]
  simp only [hpair, rampCorr, hadd, hscale, headingTimes, wave, waveDir, dot2, gmul, gconj,
    Prod.mk.injEq]
  constructor <;> ring

theorem pair_number_of_two_ramps (a b c d β γ : ℤ) (x : ℤ × ℤ) :
    hpair (ramp a b β x) (ramp c d γ x) =
      ((rampLevel a b β x * rampLevel c d γ x +
            9 * (2 * dot2 (waveDir a b) (waveDir c d) - (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2))) *
          (hpair (wave a b) (wave c d)).1, 0) := by
  rw [ramp_is_a_level_of_the_wave_and_a_fixed_correction,
    ramp_is_a_level_of_the_wave_and_a_fixed_correction,
    pair_number_of_two_patterns_each_with_a_correction, pair_number_of_two_corrections,
    (the_correction_has_no_pair_number_with_a_wave c d a b).1,
    (the_correction_has_no_pair_number_with_a_wave a b c d).2, pair_number_of_two_waves]
  simp only [Prod.mk.injEq]; constructor <;> ring

theorem weight_is_the_pair_number_of_a_pattern_with_itself (x : Headings) :
    hpair x x = (hweight x, 0) := by
  simp only [hpair, hweight, gmul, gconj, Prod.mk.injEq]; constructor <;> ring

theorem weight_of_a_ramp (a b β : ℤ) (x : ℤ × ℤ) :
    hweight (ramp a b β x) =
      (rampLevel a b β x ^ 2 + 9 * (a ^ 2 + b ^ 2) ^ 2) * hweight (wave a b) := by
  have h := pair_number_of_two_ramps a b a b β β x
  rw [weight_is_the_pair_number_of_a_pattern_with_itself,
    weight_is_the_pair_number_of_a_pattern_with_itself] at h
  have h1 := congrArg Prod.fst h
  simp only [dot2, waveDir] at h1
  rw [h1]; ring

/-- The stripe law for two ramps at one place. -/
theorem the_stripe_law_for_ramps (a b c d β γ : ℤ) (x : ℤ × ℤ) :
    2 * (hpair (ramp a b β x) (ramp c d γ x)).1 ^ 2 =
      (rampLevel a b β x * rampLevel c d γ x +
            9 * (2 * dot2 (waveDir a b) (waveDir c d) - (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2))) ^ 2 *
        (hweight (wave a b) * hweight (wave c d) +
          4 * ((hflow (wave a b)).1 * (hflow (wave c d)).1 + (hflow (wave a b)).2 * (hflow (wave c d)).2)) := by
  rw [pair_number_of_two_ramps, ← the_stripe_law]; ring

/-- How far two ramps fall short of the long-wave law. -/
theorem the_shortfall_of_two_ramps (l l' L L' c : ℤ) :
    (l ^ 2 + 9 * L ^ 2) * (l' ^ 2 + 9 * L' ^ 2) - (l * l' + 9 * (2 * c - L * L')) ^ 2 =
      9 * (l * L' - l' * L) ^ 2 + 36 * (L * L' - c) * (l * l' + 9 * c) := by
  ring

/-- The same where the two ramps are equally steep: each level is `m` times the length of its direction. -/
theorem the_shortfall_of_two_ramps_of_one_steepness (m L L' c : ℤ) :
    ((m * L) ^ 2 + 9 * L ^ 2) * ((m * L') ^ 2 + 9 * L' ^ 2) -
        (m * L * (m * L') + 9 * (2 * c - L * L')) ^ 2 =
      36 * (L * L' - c) * (m ^ 2 * (L * L') + 9 * c) := by
  ring

end APFPaper6.TurnRule

namespace APFPaper6.TurnRule3

theorem ramp3_is_a_level_of_the_wave_and_a_fixed_correction (a b c d β : ℤ) (x : V3) :
    ramp3 a b c d β x = h6add (h6scale (rampLevel3 a b c d β x) (wave3 a b c d)) (rampCorr3 a b c d) := by
  ext <;>
    simp only [ramp3, rampLevel3, rampCorr3, h6add, nadd, h6scale, nscale, headingTimes3, wave3,
      waveDir3, dot] <;>
    ring

theorem the_table3_is_the_same_on_either_side_of_a_pair_number (x y : Headings6) :
    h6pair (tableStep3 x) y = h6pair x (tableStep3 y) := by
  ext <;> simp only [h6pair, nadd, tableStep3, plus5, qmul, qconj] <;> ring

theorem pair_number_of_two_patterns3_each_with_a_correction (s t : ℤ) (x y z w : Headings6) :
    h6pair (h6add (h6scale s x) y) (h6add (h6scale t z) w) =
      nadd (nadd (nscale (s * t) (h6pair x z)) (nscale s (h6pair x w)))
        (nadd (nscale t (h6pair y z)) (h6pair y w)) := by
  ext <;> simp only [h6pair, h6add, nadd, h6scale, nscale, qmul, qconj] <;> ring

theorem the_correction_of_a_ramp3_is_a_bottom_pattern (a b c d : ℤ) :
    tableStep3 (rampCorr3 a b c d) = h6scale (-1) (rampCorr3 a b c d) := by
  ext <;>
    simp only [tableStep3, plus5, qmul, rampCorr3, h6add, nadd, h6scale, nscale, headingTimes3, wave3,
      waveDir3] <;>
    ring

theorem the_correction3_has_no_pair_number_with_a_wave (a b c d e f g h : ℤ) :
    h6pair (wave3 e f g h) (rampCorr3 a b c d) = ⟨0, 0, 0, 0⟩ ∧
      h6pair (rampCorr3 a b c d) (wave3 e f g h) = ⟨0, 0, 0, 0⟩ := by
  constructor <;>
    · ext <;>
        simp only [h6pair, nadd, qmul, qconj, rampCorr3, h6add, h6scale, nscale, headingTimes3, wave3,
          waveDir3] <;>
        ring

theorem pair_number_of_two_corrections3 (a b c d e f g h : ℤ) :
    h6pair (rampCorr3 a b c d) (rampCorr3 e f g h) =
      nscale
        (25 * (3 * dot (waveDir3 a b c d) (waveDir3 e f g h) -
            (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2)))
        (h6pair (wave3 a b c d) (wave3 e f g h)) := by
  rw [pair_number_of_two_waves3]
  ext <;>
    simp only [h6pair, nadd, qmul, qconj, rampCorr3, h6add, h6scale, nscale, headingTimes3, wave3,
      waveDir3, dot] <;>
    ring

theorem pair_number_of_two_ramps3 (a b c d e f g h β γ : ℤ) (x : V3) :
    h6pair (ramp3 a b c d β x) (ramp3 e f g h γ x) =
      nscale
        (rampLevel3 a b c d β x * rampLevel3 e f g h γ x +
          25 * (3 * dot (waveDir3 a b c d) (waveDir3 e f g h) -
            (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2)))
        (h6pair (wave3 a b c d) (wave3 e f g h)) := by
  rw [ramp3_is_a_level_of_the_wave_and_a_fixed_correction,
    ramp3_is_a_level_of_the_wave_and_a_fixed_correction,
    pair_number_of_two_patterns3_each_with_a_correction, pair_number_of_two_corrections3,
    (the_correction3_has_no_pair_number_with_a_wave e f g h a b c d).1,
    (the_correction3_has_no_pair_number_with_a_wave a b c d e f g h).2]
  ext <;> simp only [nadd, nscale] <;> ring

theorem weight3_is_the_pair_number_of_a_pattern_with_itself (x : Headings6) :
    h6pair x x = ⟨h6weight x, 0, 0, 0⟩ := by
  ext <;> simp only [h6pair, h6weight, weight, nadd, qmul, qconj] <;> ring

theorem weight_of_a_ramp3 (a b c d β : ℤ) (x : V3) :
    h6weight (ramp3 a b c d β x) =
      (rampLevel3 a b c d β x ^ 2 + 50 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) *
        h6weight (wave3 a b c d) := by
  have h0 := pair_number_of_two_ramps3 a b c d a b c d β β x
  rw [weight3_is_the_pair_number_of_a_pattern_with_itself,
    weight3_is_the_pair_number_of_a_pattern_with_itself] at h0
  have h1 := congrArg Num4.r h0
  simp only [nscale] at h1
  rw [h1, the_direction3_has_a_whole_length]; ring

/-- The stripe law for two ramps at one place, three directions. -/
theorem the_stripe_law_for_ramps3 (a b c d e f g h β γ : ℤ) (x : V3) :
    2 * ((h6pair (ramp3 a b c d β x) (ramp3 e f g h γ x)).r ^ 2 +
          (h6pair (ramp3 a b c d β x) (ramp3 e f g h γ x)).x ^ 2) =
      (rampLevel3 a b c d β x * rampLevel3 e f g h γ x +
            25 * (3 * dot (waveDir3 a b c d) (waveDir3 e f g h) -
              (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2))) ^ 2 *
        (h6weight (wave3 a b c d) * h6weight (wave3 e f g h) +
          9 * dot (h6flow (wave3 a b c d)) (h6flow (wave3 e f g h))) := by
  rw [pair_number_of_two_ramps3, ← the_stripe_law3]; simp only [nscale]; ring

/-- How far two ramps fall short of the long-wave law, three directions. -/
theorem the_shortfall_of_two_ramps3 (l l' L L' c : ℤ) :
    (l ^ 2 + 50 * L ^ 2) * (l' ^ 2 + 50 * L' ^ 2) - (l * l' + 25 * (3 * c - L * L')) ^ 2 =
      50 * (l * L' - l' * L) ^ 2 + 75 * (L * L' - c) * (2 * l * l' + 25 * (L * L' + 3 * c)) := by
  ring

/-- The same where the two ramps are equally steep. -/
theorem the_shortfall_of_two_ramps3_of_one_steepness (m L L' c : ℤ) :
    ((m * L) ^ 2 + 50 * L ^ 2) * ((m * L') ^ 2 + 50 * L' ^ 2) -
        (m * L * (m * L') + 25 * (3 * c - L * L')) ^ 2 =
      75 * (L * L' - c) * (2 * m ^ 2 * (L * L') + 25 * (L * L' + 3 * c)) := by
  ring

end APFPaper6.TurnRule3
