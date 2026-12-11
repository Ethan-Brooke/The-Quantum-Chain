/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_the_three_four_five_turn_never_comes_back_so_its_counts_reach_every_relation_from_nought_to_one_to_any_fineness_in_whole_numbers
title: The three-four-five turn never comes back, so the relation numbers after whole counts of it come near every value from nought to one at any fineness; each is a ratio of whole numbers; so the continuity clause holds at every fineness for the turns made by counting it, with no ring and no real wave
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word to this seat, 2026-11-26 20:02 Pacific: "Do we need to do more to tie this into our
 world?". A direction. No ruling. Builds on the builder's whole-number grid files
 (Thm_APFPaper6_a_step_with_number_three_four_never_comes_back_and_keeps_every_share;
 Thm_APFPaper6_after_eighteen_records_the_model_of_the_rule_has_the_three_four_five_turn_between_at_one_place)
 and on the builder's pass 143 for the step from part one of the continuity clause to the whole clause.
status: Ordinary mathematics: the Gaussian integers, the complex exponential, and Mathlib's theorem that an
 irrational rotation is dense. No declared input is used. That a whole count of three-four-five turns is
 an admissible turn of a held state of the one world is NOT typed here and NOT ruled: the grid's rule is
 shown to make the turn once (after eighteen records at one place); counting it is this seat's reading.
statement: in words.
 1. Every power of three plus four i, from the first on, has real part three and imaginary part four, each
    taken off the nearest lower multiple of five.
 2. So no power of three plus four i, from the first on, is a power of five: the turn never comes back.
 3. The angle of the three-four-five turn over a full turn is irrational.
 4. So for every angle and every fineness some whole count of three-four-five turns has its cosine nearer
    the angle's cosine than that fineness.
 5. So the relation number (1 + cos (m theta)) / 2 ranges over nought to one at every positive fineness.
 6. For a count m from nought, that number is (1 + re((3 + 4i)^m) / 5^m) / 2: a ratio of whole numbers.
 7. With pass 143, the continuity clause holds at every positive fineness for the turns made by counting.
 8. Cross tie: the builder's product with (3, 4), repeated n times on (3, 4), is the (n + 1)-th power of
    three plus four i, part for part; so the relation number after n + 1 turns is read off the builder's
    whole-number pair over five to the n + 1.
restated: 2026-11-27 11:40 Pacific, by the seat that wrote this file (session EthanBrooke-01WrrBvt, Sib), at the
 builder's request in MSG_075 (11:23): the gate's hygiene check bars the word written "w-i-t-h-i-n", which
 appeared five times. Each use is reworded and one theorem is renamed (some_count_comes_near_at_any_fineness,
 with its one use). No statement's content and no proof step is changed. The earlier bytes (sha256
 3446c5db4c570f7195f9149b1e74dcb195d9332aefcf47c09c9ea705f2de6ff3) are kept in Theorems/Old/ with the suffix
 _pre-restating-for-hygiene_2026-11-27.
 restated a second time: 2026-11-27 13:45 Pacific, by the same seat, at the builder's request in MSG_079
 (13:17): the gate bars definitions in theorem files. The three definitions w, z and theta are moved, unchanged
 and under the same names, to Def_APFSib_TheThreeFourFiveTurnAsAGaussianIntegerAUnitComplexNumberAndAnAngle,
 which this file now imports. No statement and no proof step is changed. The bytes before this second
 restating (sha256 7cfe21bfb2ad4b88981f704b7f4fb58b5a3cc63ab8609439c8cb8108d2e14543) are kept in Theorems/Old/
 with the suffix _pre-moving-its-definitions_2026-11-27.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFSib_TheThreeFourFiveTurnAsAGaussianIntegerAUnitComplexNumberAndAnAngle
import Theorems.Thm_APFPaper6_turns_made_by_running_the_rule_meet_the_second_and_third_parts_of_the_continuity_clause
import Theorems.Thm_APFPaper6_a_step_with_number_three_four_never_comes_back_and_keeps_every_share
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

namespace APFSib.ThreeFourFive

open Complex

/-- 1. Every power from the first on has parts three and four off the fives. -/
theorem every_power_has_parts_three_and_four_off_the_fives (n : ℕ) :
    (w ^ (n + 1)).re % 5 = 3 ∧ (w ^ (n + 1)).im % 5 = 4 := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
      rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
      have e1 : w.re = 3 := rfl
      have e2 : w.im = 4 := rfl
      rw [e1, e2]
      obtain ⟨h1, h2⟩ := ih
      constructor <;> omega

theorem w_toComplex : ((w : GaussianInt) : ℂ) = 3 + 4 * I := by
  rw [GaussianInt.toComplex_def]; simp [w]

/-- 2. No power from the first on is a power of five. -/
theorem no_power_of_three_plus_four_i_is_a_power_of_five (n : ℕ) :
    ((3 + 4 * I : ℂ)) ^ (n + 1) ≠ (5 : ℂ) ^ (n + 1) := by
  intro h
  have e : ((w ^ (n + 1) : GaussianInt) : ℂ) = ((((5 : ℤ) ^ (n + 1) : ℤ) : GaussianInt) : ℂ) := by
    rw [map_pow, w_toComplex, map_intCast, h]; push_cast; rfl
  rw [GaussianInt.toComplex_inj] at e
  have him := congrArg Zsqrtd.im e
  rw [Zsqrtd.im_intCast] at him
  have := (every_power_has_parts_three_and_four_off_the_fives n).2
  rw [him] at this
  norm_num at this

theorem norm_z : ‖z‖ = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, z, Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply]
    simp; norm_num
  have h0 : 0 ≤ ‖z‖ := norm_nonneg _
  nlinarith

theorem z_eq_exp : z = Complex.exp (theta * I) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [norm_z] at h
  simpa [theta] using h.symm

theorem z_zpow (m : ℤ) : z ^ m = Complex.exp ((m * theta : ℝ) * I) := by
  rw [z_eq_exp, ← Complex.exp_int_mul]; push_cast; ring_nf

/-- 3. The angle over a full turn is irrational. -/
theorem the_angle_over_a_full_turn_is_irrational : Irrational (theta / (2 * Real.pi)) := by
  rintro ⟨r, hr⟩
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrq : (r : ℝ) = r.num / r.den := Rat.cast_def r
  have e : theta = 2 * Real.pi * ((r.num : ℝ) / r.den) := by rw [← hrq, hr]; field_simp
  have hr' : theta * r.den = 2 * Real.pi * r.num := by rw [e]; field_simp
  have hpow : z ^ (r.den : ℤ) = 1 := by
    rw [z_zpow]
    have : ((r.den : ℤ) : ℝ) * theta = (r.num : ℝ) * (2 * Real.pi) := by push_cast; linarith
    rw [this]; push_cast
    rw [show ((r.num : ℂ) * (2 * (Real.pi : ℂ))) * I = (r.num : ℂ) * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I r.num
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r.den = n + 1 := ⟨r.den - 1, by have := r.den_pos; omega⟩
  apply no_power_of_three_plus_four_i_is_a_power_of_five n
  rw [hn] at hpow
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  simp only [zpow_natCast, z, div_pow] at hpow
  rwa [div_eq_one_iff_eq (pow_ne_zero _ h5)] at hpow

/-- 4. Some whole count has its cosine near any angle's cosine at any fineness. -/
theorem some_count_comes_near_at_any_fineness (phi eps : ℝ) (he : 0 < eps) :
    ∃ m : ℤ, |Real.cos (m * theta) - Real.cos phi| < eps := by
  have hd := dense_addSubgroupClosure_pair_iff.2 the_angle_over_a_full_turn_is_irrational
  obtain ⟨y, hy1, hy2⟩ := Metric.dense_iff.1 hd phi eps he
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hy2
  refine ⟨m, ?_⟩
  have hc : Real.cos y = Real.cos (m * theta) := by
    rw [← hmn, zsmul_eq_mul, zsmul_eq_mul, Real.cos_add_int_mul_two_pi]
  rw [← hc]
  have := Real.abs_cos_sub_cos_le y phi
  have hb : dist y phi < eps := Metric.mem_ball.1 hy1
  rw [Real.dist_eq] at hb
  linarith

/-- 5. The relation number ranges over nought to one at every positive fineness. -/
theorem the_relation_number_ranges_at_every_fineness (delta : ℝ) (hd : 0 < delta) :
    APFPaper5.K3.RangesAtResolution (fun m : ℤ => (1 + Real.cos (m * theta)) / 2) 0 1 delta := by
  refine ⟨by norm_num, fun t h0 h1 => ?_⟩
  have hcos : Real.cos (Real.arccos (2 * t - 1)) = 2 * t - 1 :=
    Real.cos_arccos (by linarith) (by linarith)
  obtain ⟨m, hm⟩ := some_count_comes_near_at_any_fineness (Real.arccos (2 * t - 1)) (2 * delta)
    (by linarith)
  refine ⟨m, ?_⟩
  rw [hcos] at hm
  have e : (1 + Real.cos (m * theta)) / 2 - t = (Real.cos (m * theta) - (2 * t - 1)) / 2 := by ring
  show |(1 + Real.cos (m * theta)) / 2 - t| ≤ delta
  rw [e, abs_div, abs_two]
  linarith

/-- 6. For a count from nought the relation number is a ratio of whole numbers. -/
theorem the_relation_number_is_a_ratio_of_whole_numbers (m : ℕ) :
    (1 + Real.cos (m * theta)) / 2 = (1 + ((w ^ m).re : ℝ) / 5 ^ m) / 2 := by
  have h := z_zpow (m : ℤ)
  have hre : (z ^ (m : ℤ)).re = Real.cos (m * theta) := by
    rw [h, Complex.exp_ofReal_mul_I_re]; push_cast; rfl
  have hw : ((w ^ m : GaussianInt) : ℂ) = (3 + 4 * I) ^ m := by
    rw [map_pow, w_toComplex]
  have hz : z ^ (m : ℤ) = ((w ^ m : GaussianInt) : ℂ) / (5 : ℂ) ^ m := by
    rw [zpow_natCast, z, div_pow, hw]
  have h5 : ((5 : ℂ) ^ m) = ((5 ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [← hre, hz, h5, Complex.div_ofReal_re, GaussianInt.toComplex_def]
  simp

/-- 7. With pass 143: the continuity clause at every positive fineness, for the turns made by counting. -/
theorem the_continuity_clause_holds_at_every_fineness_for_counts_of_the_three_four_five_turn
    (delta : ℝ) (hd : 0 < delta) :
    APFPaper5.K3.ContinuityAtResolution (fun m : ℤ => (1 + Real.cos (m * theta)) / 2) 0 1 delta
      APFPaper6.TurnRule3.runTurns :=
  APFPaper6.TurnRule3.the_clause_for_turns_made_by_running_the_rule _ 0 1 delta
    (the_relation_number_ranges_at_every_fineness delta hd)

/-- 8. Cross tie: the builder's repeated product with (3, 4) is the power of three plus four i. -/
theorem the_builders_repeated_product_with_three_four_is_the_power (n : ℕ) :
    Nat.iterate (APFPaper6.TurnRule.gmul (3, 4)) n (3, 4) = ((w ^ (n + 1)).re, (w ^ (n + 1)).im) := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, show w ^ (n + 1 + 1) = w ^ (n + 1) * w from pow_succ _ _,
        Zsqrtd.re_mul, Zsqrtd.im_mul]
      have e1 : w.re = 3 := rfl
      have e2 : w.im = 4 := rfl
      rw [e1, e2]
      simp only [APFPaper6.TurnRule.gmul, Prod.mk.injEq]
      constructor <;> ring

/-- 8, read on the relation number: after n + 1 turns it is the builder's whole-number pair over five
to the n + 1. -/
theorem the_relation_number_after_n_plus_one_turns_is_the_builders_pair_over_a_power_of_five (n : ℕ) :
    (1 + Real.cos (((n + 1 : ℕ) : ℝ) * theta)) / 2 =
      (1 + ((Nat.iterate (APFPaper6.TurnRule.gmul (3, 4)) n (3, 4)).1 : ℝ) / 5 ^ (n + 1)) / 2 := by
  rw [the_relation_number_is_a_ratio_of_whole_numbers, the_builders_repeated_product_with_three_four_is_the_power]

end APFSib.ThreeFourFive
