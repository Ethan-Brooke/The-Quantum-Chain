/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_stripe_law
title: The stripe law with two directions: for two long-wave patterns, twice the square of their pair number is the product of their weights and four times the product of their flows; so waves along one line have the full pair number, waves at a right angle half its square, and waves head on none
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWaves. The author's "Prove it in lean" of 2026-11-19 10:06 HST and his ruling of
 09:56 HST (which ways meet). NOTE_what_the_choice_of_which_ways_meet_does_to_interference_2026-11-19,
 where the law was by machine. The patterns and the identities were found by machine and are proved here.
consumes_inputs: none.
statement: (waves_are_top_patterns) the table of pass 60 multiplies wave a b by three.
 (a_top_pattern_on_the_lines_is_a_wave) a pattern whose numbers lie on the four lines of pass 64 and that
 the table multiplies by three is, doubled, a wave. (a_wave_is_carried_along_its_direction) to the first
 order: the table and one, applied to the wave with each heading's number multiplied by its hop along the
 wave's direction, give the wave times twice the length of that direction. (weight_of_a_wave,
 flow_of_a_wave, the_direction_has_a_whole_length, a_wave_flows_at_half_its_weight) the weight is eight
 times a squared and b squared; the flow is four times the direction; the direction's length is a
 squared and b squared; so the flow has half the size of the weight. (pair_number_of_two_waves) eight
 times (a c + b d), with no second part. (the_stripe_law) twice the pair number squared is the product of
 the two weights and four times the product of the two flows. (weight_of_two_patterns_laid_together) two
 patterns laid together with strengths s and t weigh s squared times the first weight, t squared times
 the second, and twice s t times the pair number. (head_on_waves_have_no_pair_number,
 no_pair_number_iff_the_flows_are_opposite, waves_at_a_right_angle_have_half) the three cases.
 (place_number_of_a_wave, the_place_number_has_one_size_whatever_the_direction,
 the_place_number_multiplied_by_itself_is_the_direction) if headings did not count, a wave would send to
 a place the number (4a, 4b), of one size whatever its direction, and that number multiplied by itself
 is sixteen times the direction. (a_ramp_of_a_wave_is_carried,
 a_ramp_lowered_is_the_ramp_moved_along_its_direction) one record of the rule takes the ramp of a wave
 to three times the ramp with its level lowered by four times the direction's length; lowering the level
 by eight times that length squared is moving the ramp by the direction itself. So the rule carries the
 ramp along its direction at half a hop a record, exactly. (the_weight_run_forward_for_three_records)
 run forward from one way at the start, the weights added over the places are 5, 25 and 157, the pair
 totals of pass 63.
reading: divide by the two weights. The pair number over the weight, squared, is a half of one and the
 cosine of the angle between the two directions: the cosine of half the angle, squared. The stripes two
 crossing waves make are the term with the pair number in the weight of the two laid together.
not_claimed: anything for a wave of a set length (the law is typed for the long-wave patterns and their
 ramps; by machine a wave 32 hops long falls about one part in a hundred short); that what is counted
 where ways meet is the weight (not ruled); that this is the ledger's rule; that nature has been asked;
 the speed of light.
-/
import Definitions.Def_APFPaper6_LongWaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem waves_are_top_patterns (a b : ℤ) : tableStep (1, 1) (wave a b) = hscale 3 (wave a b) := by
  ext <;> simp [tableStep, wave, hscale, gmul] <;> ring

theorem a_top_pattern_on_the_lines_is_a_wave (x : Headings) (he : x.east.2 = 0)
    (hn : x.north.1 = x.north.2) (hw : x.west.1 = 0) (hs : x.south.1 = -x.south.2)
    (htop : tableStep (1, 1) x = hscale 3 x) : hscale 2 x = wave x.east.1 x.west.2 := by
  rw [Headings.ext_iff] at htop
  obtain ⟨h1, h2, h3, h4⟩ := htop
  simp only [tableStep, gmul, hscale, Prod.mk.injEq] at h1 h2 h3 h4
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  obtain ⟨h3a, h3b⟩ := h3
  obtain ⟨h4a, h4b⟩ := h4
  ext <;> simp only [hscale, wave] <;> omega

theorem a_wave_is_carried_along_its_direction (a b : ℤ) :
    hadd (tableStep (1, 1) (headingTimes (waveDir a b) (wave a b)))
        (headingTimes (waveDir a b) (wave a b)) =
      hscale (2 * (a ^ 2 + b ^ 2)) (wave a b) := by
  ext <;> simp [tableStep, wave, waveDir, hscale, hadd, headingTimes, gmul] <;> ring

theorem weight_of_a_wave (a b : ℤ) : hweight (wave a b) = 8 * (a ^ 2 + b ^ 2) := by
  simp only [hweight, wave]; ring

theorem flow_of_a_wave (a b : ℤ) :
    hflow (wave a b) = (4 * (waveDir a b).1, 4 * (waveDir a b).2) := by
  simp only [hflow, wave, waveDir, Prod.mk.injEq]; constructor <;> ring

theorem the_direction_has_a_whole_length (a b : ℤ) :
    (waveDir a b).1 ^ 2 + (waveDir a b).2 ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
  simp only [waveDir]; ring

theorem a_wave_flows_at_half_its_weight (a b : ℤ) :
    4 * ((hflow (wave a b)).1 ^ 2 + (hflow (wave a b)).2 ^ 2) = hweight (wave a b) ^ 2 := by
  rw [flow_of_a_wave, weight_of_a_wave]; simp only [waveDir]; ring

theorem pair_number_of_two_waves (a b c d : ℤ) :
    hpair (wave a b) (wave c d) = (8 * (a * c + b * d), 0) := by
  simp only [hpair, wave, gmul, gconj, Prod.mk.injEq]; constructor <;> ring

/-- The stripe law. -/
theorem the_stripe_law (a b c d : ℤ) :
    2 * (hpair (wave a b) (wave c d)).1 ^ 2 =
      hweight (wave a b) * hweight (wave c d) +
        4 * ((hflow (wave a b)).1 * (hflow (wave c d)).1 + (hflow (wave a b)).2 * (hflow (wave c d)).2) := by
  rw [pair_number_of_two_waves, weight_of_a_wave, weight_of_a_wave, flow_of_a_wave, flow_of_a_wave]
  simp only [waveDir]; ring

theorem weight_of_two_patterns_laid_together (s t : ℤ) (x y : Headings) :
    hweight (hadd (hscale s x) (hscale t y)) =
      s ^ 2 * hweight x + t ^ 2 * hweight y + 2 * s * t * (hpair x y).1 := by
  simp only [hweight, hadd, hscale, hpair, gmul, gconj]; ring

theorem head_on_waves_have_no_pair_number (a b : ℤ) :
    hflow (wave (-b) a) = (-(hflow (wave a b)).1, -(hflow (wave a b)).2) ∧
      hpair (wave a b) (wave (-b) a) = (0, 0) := by
  constructor
  · rw [flow_of_a_wave, flow_of_a_wave]; simp only [waveDir, Prod.mk.injEq]; constructor <;> ring
  · rw [pair_number_of_two_waves]; simp only [Prod.mk.injEq]; constructor
    · ring
    · trivial

theorem no_pair_number_iff_the_flows_are_opposite (a b c d : ℤ) :
    (hpair (wave a b) (wave c d)).1 = 0 ↔
      4 * ((hflow (wave a b)).1 * (hflow (wave c d)).1 + (hflow (wave a b)).2 * (hflow (wave c d)).2) =
        -(hweight (wave a b) * hweight (wave c d)) := by
  have h := the_stripe_law a b c d
  constructor
  · intro h0; rw [h0] at h; linarith
  · intro h1
    have : 2 * (hpair (wave a b) (wave c d)).1 ^ 2 = 0 := by rw [h]; linarith
    have h2 : (hpair (wave a b) (wave c d)).1 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp h2

theorem waves_at_a_right_angle_have_half (a b c d : ℤ)
    (hperp : (hflow (wave a b)).1 * (hflow (wave c d)).1 + (hflow (wave a b)).2 * (hflow (wave c d)).2 = 0) :
    2 * (hpair (wave a b) (wave c d)).1 ^ 2 = hweight (wave a b) * hweight (wave c d) := by
  have h := the_stripe_law a b c d
  rw [hperp] at h; linarith

theorem place_number_of_a_wave (a b : ℤ) : hsum (wave a b) = (4 * a, 4 * b) := by
  simp only [hsum, wave, Prod.mk.injEq]; constructor <;> ring

theorem the_place_number_has_one_size_whatever_the_direction (a b : ℤ) :
    (hsum (wave a b)).1 ^ 2 + (hsum (wave a b)).2 ^ 2 = 2 * hweight (wave a b) := by
  rw [place_number_of_a_wave, weight_of_a_wave]; ring

theorem the_place_number_multiplied_by_itself_is_the_direction (a b : ℤ) :
    gmul (hsum (wave a b)) (hsum (wave a b)) = (16 * (waveDir a b).1, 16 * (waveDir a b).2) := by
  rw [place_number_of_a_wave]; simp only [gmul, waveDir, Prod.mk.injEq]; constructor <;> ring

theorem a_ramp_of_a_wave_is_carried (a b β : ℤ) (x : ℤ × ℤ) :
    fieldStep (ramp a b β) x = hscale 3 (ramp a b (β - 4 * (a ^ 2 + b ^ 2)) x) := by
  ext <;> simp [fieldStep, ramp, tableStep, wave, waveDir, hscale, hadd, headingTimes, gmul] <;> ring

theorem a_ramp_lowered_is_the_ramp_moved_along_its_direction (a b β : ℤ) (x : ℤ × ℤ) :
    ramp a b (β - 8 * (a ^ 2 + b ^ 2) ^ 2) x =
      ramp a b β (x.1 - (waveDir a b).1, x.2 - (waveDir a b).2) := by
  ext <;> simp only [ramp, wave, waveDir, hscale, hadd, headingTimes] <;> ring

theorem the_weight_run_forward_for_three_records :
    boxSum 1 (fun x => hweight (fieldStep startField x)) = 5 ∧
      boxSum 2 (fun x => hweight (fieldStep (fieldStep startField) x)) = 25 ∧
      boxSum 3 (fun x => hweight (fieldStep (fieldStep (fieldStep startField)) x)) = 157 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end APFPaper6.TurnRule
