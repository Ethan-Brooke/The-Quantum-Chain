/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_stripe_law_for_ramps
title: The stripe law for a wave taken to the first order: the first correction changes no pair number and no weight; for two ramps the pair number and the weights are the long-wave ones times known factors, and the shortfall from the long-wave law is a known remainder of the second order
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 22a8e90d5287e252a959371628ddddf5adf307a04a6fa7b2e2763fb44b781509), kept in Old/ as
 Thm_APFPaper6_the_stripe_law_for_ramps_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 10 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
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
