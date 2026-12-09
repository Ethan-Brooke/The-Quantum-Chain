/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K3_clause_18_derived_in_the_one_world_of_record_at_one_link_a_loop_word_of_one_way_turns_the_part_with_the_axis_by_two_plus_i_so_its_repeats_carry_the_three_four_five_turn_to_any_fineness
title: K3's clause 18 (connected effective holonomy), read to any fineness, derived in the one world of record at one link of count one. One way's loop word (the making at the origin with the axis, nine ticks, the making at (-1, -1, -1) with the axis, three ticks, the making at the origin with the axis) multiplies the part with the axis at the origin by 2 + i and leaves nought elsewhere. Twice over it is five times the three-four-five turn, so its repeats carry every whole-number count of that turn; some count comes nearer any turn than any fineness, distinct counts are distinct, and each is on the circle. At even links the same word multiplies by three and turns nothing
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 12:42 Pacific: "This can be derived from existing work", of
 call 36. The builder's pass 246 (the one world of record at one link of count one: runThrough, witnessLinks 1,
 sixTicksThrough, and the tick through links), pass 245 (the mirror), and the call 35 ruling (a word's action at a
 place is the word followed by a making there). This seat's files of 11-26 (the three-four-five turn, z) and of
 11:20 today (K3 clauses 16, 17, 19 and 20: its counts on the circle, near every turn, distinct, and near the
 identity to first order). Paper 5 Supplement v7.33, Q4: effective relative-loop holonomy on the Held carrier
 (lines 59 and 1561 to 1625), and the circle from one exact infinite-order gate with a bounded normalized orbit,
 a rational trace forcing infinite order (lines 3551 to 3562).
status: Theorems about the SUPPLIED one world of record at one link of count one, one way, at the origin. No
 declared input is used. Nothing is derived from the inputs.
statement: in words.
 1. Six ticks from a number held at the origin alone leave, at the places (-2, -2, -2), (-2, -2, 0) and
    (-2, 0, 0), numbers written out, at any link count; at (-2, 0, -2) one number with the link and another at
    even links.
 2. With the link, nine ticks from a number held at the origin leave, on the side with the axis at (-1, -1, -1),
    2 + i times its part with the axis plus a share of its other part. At even links they leave three times
    its part with the axis plus a share of its other part.
 3. Three ticks bring a part with the axis held at (-1, -1, -1) to the origin unchanged, at any link count.
 4. A list of steps run after another is the two run in turn; one making is a field held at one place.
 5. With the link, the loop word takes every field to the field held at the origin alone whose part with the
    axis is 2 + i times the part with the axis there before, and whose other part is nought. At even links it
    takes it to three times that part.
 6. So with the link the loop word n times over multiplies a part with the axis held at the origin by 2 + i,
    n times, and leaves nought elsewhere.
 7. 2 + i squared is five times the three-four-five turn z. So the loop word twice n times over multiplies the
    part with the axis by five to the n times z to the n.
 8. For every turn and every fineness some whole number n has z to the n nearer that turn than the fineness.
    Distinct whole numbers give distinct turns. Each z to the n is on the circle.
 9. Read on the real plane of that part, z is a rotation with trace six fifths: rational, and between minus two
    and two.
 10. The loop word's ticks run along the second, third and first axes in turn, four times; the word n times over
     runs them 4n times. That is the order the one world's contexts give a way's ticks from its first context.
 11. The theorem of record joins 5 to 10.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or clause 18, is discharged. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ALoopWordOfOneWayInTheOneWorldOfRecordAndWhatItDoesToThePartWithTheAxisAtTheOrigin
import Theorems.Thm_APFOne_the_one_world_of_record_at_one_link_of_count_one_holds_the_forms_turns_loops_the_square_the_mirror_rule_and_K2s_clauses_4_6_7a_8_10_and_12_at_a_place
import Theorems.Thm_APFSib_K3_clauses_16_17_19_and_20_read_to_any_fineness_no_word_of_the_one_world_reverses_the_common_quarter_turn_and_the_three_four_five_turn_fills_the_circle_faithfully_with_first_order_i

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror

namespace APFSib.Holonomy

theorem six_ticks_at_minus_two_minus_two_minus_two (n : ZMod 4) (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks n) (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, -2, -2⟩ =
      ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_ticks_at_minus_two_nought_minus_two_with_the_link (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, -2⟩ =
      ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, iPow_one_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_at_minus_two_nought_minus_two_at_even_links (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks 0) (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, -2⟩ =
      ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_at_minus_two_minus_two_nought (n : ZMod 4) (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks n) (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, -2, 0⟩ =
      ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_at_minus_two_nought_nought (n : ZMod 4) (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks n) (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_ticks_are_six_then_three (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L nineTicks ψ = tickThrough 0 (L 0) (tickThrough 2 (L 2) (tickThrough 1 (L 1)
      (sixTicksThrough L ψ))) := rfl

theorem with_the_link_nine_ticks_leave_two_plus_i_times_the_part_with_the_axis_at_the_loop_place (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough (APFOne.Quarter.witnessLinks 1) nineTicks
      (onlyAt ⟨0, 0, 0⟩ v) loopPlace) =
    ⟨2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z, 0, 0⟩ := by
  rw [nine_ticks_are_six_then_three]
  simp only [loopPlace, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, V3.mk.injEq]
  norm_num
  rw [six_ticks_at_minus_two_minus_two_minus_two, six_ticks_at_minus_two_minus_two_nought,
    six_ticks_at_minus_two_nought_nought, six_ticks_at_minus_two_nought_minus_two_with_the_link]
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem at_even_links_nine_ticks_leave_three_times_the_part_with_the_axis_at_the_loop_place (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough (APFOne.Quarter.witnessLinks 0) nineTicks
      (onlyAt ⟨0, 0, 0⟩ v) loopPlace) = ⟨3 * v.r + v.z, 3 * v.x - v.y, 0, 0⟩ := by
  rw [nine_ticks_are_six_then_three]
  simp only [loopPlace, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, V3.mk.injEq]
  norm_num
  rw [six_ticks_at_minus_two_minus_two_minus_two, six_ticks_at_minus_two_minus_two_nought,
    six_ticks_at_minus_two_nought_nought, six_ticks_at_minus_two_nought_minus_two_at_even_links]
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_ticks_bring_the_part_with_the_axis_from_the_loop_place_to_the_origin (n : ZMod 4) (a b : ℤ) :
    APFPaper6.MarkWorld.partOn true (runThrough (APFOne.Quarter.witnessLinks n) threeTicks
      (onlyAt loopPlace ⟨a, b, 0, 0⟩) ⟨0, 0, 0⟩) = ⟨a, b, 0, 0⟩ := by
  simp only [threeTicks, runThrough, loopPlace, tickThrough, APFOne.Quarter.witnessLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [iPow_zero, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp


theorem runThrough_append (L : APFOne.Quarter.LinksQ) (l1 l2 : List OneStep) (ψ : V3 → Num4) :
    runThrough L (l1 ++ l2) ψ = runThrough L l2 (runThrough L l1 ψ) := by
  induction l1 generalizing ψ with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | tick k => exact ih _
    | make q t => exact ih _
    | knock => exact ih _

theorem runThrough_one_making (L : APFOne.Quarter.LinksQ) (q : V3) (s : Bool) (ψ : V3 → Num4) :
    runThrough L [.make q s] ψ = onlyAt q (APFPaper6.MarkWorld.partOn s (ψ q)) := rfl

theorem with_the_link_the_loop_word_takes_every_field_to_two_plus_i_times_the_part_with_the_axis_at_the_origin
    (ψ : V3 → Num4) :
    runThrough (APFOne.Quarter.witnessLinks 1) loopWord ψ =
      onlyAt ⟨0, 0, 0⟩ (twoPlusI (APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩))) := by
  simp only [loopWord, runThrough_append, runThrough_one_making]
  set v := APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩) with hv
  have h9 := with_the_link_nine_ticks_leave_two_plus_i_times_the_part_with_the_axis_at_the_loop_place v
  have hy : v.y = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  have hz : v.z = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  rw [h9, hy, hz, three_ticks_bring_the_part_with_the_axis_from_the_loop_place_to_the_origin]
  congr 1
  simp only [twoPlusI, hy, hz]
  ext <;> simp

theorem at_even_links_the_loop_word_takes_every_field_to_three_times_the_part_with_the_axis_at_the_origin
    (ψ : V3 → Num4) :
    runThrough (APFOne.Quarter.witnessLinks 0) loopWord ψ =
      onlyAt ⟨0, 0, 0⟩ ⟨3 * (ψ ⟨0, 0, 0⟩).r, 3 * (ψ ⟨0, 0, 0⟩).x, 0, 0⟩ := by
  simp only [loopWord, runThrough_append, runThrough_one_making]
  set v := APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩) with hv
  have h9 := at_even_links_nine_ticks_leave_three_times_the_part_with_the_axis_at_the_loop_place v
  have hy : v.y = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  have hz : v.z = 0 := by simp [hv, APFPaper6.MarkWorld.partOn]
  rw [h9, hy, hz, three_ticks_bring_the_part_with_the_axis_from_the_loop_place_to_the_origin]
  congr 1
  simp [hv, APFPaper6.MarkWorld.partOn]

theorem partOn_true_twoPlusI_partOn_true (q : Num4) :
    APFPaper6.MarkWorld.partOn true (twoPlusI (APFPaper6.MarkWorld.partOn true q)) =
      twoPlusI (APFPaper6.MarkWorld.partOn true q) := by
  simp [twoPlusI, APFPaper6.MarkWorld.partOn]

theorem partOn_true_iterate_twoPlusI (n : ℕ) (q : Num4) :
    APFPaper6.MarkWorld.partOn true (twoPlusI^[n] (APFPaper6.MarkWorld.partOn true q)) =
      twoPlusI^[n] (APFPaper6.MarkWorld.partOn true q) := by
  induction n generalizing q with
  | zero => simp [APFPaper6.MarkWorld.partOn]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← partOn_true_twoPlusI_partOn_true q, ih]

theorem with_the_link_the_loop_word_n_times_over_multiplies_the_part_with_the_axis_by_two_plus_i_n_times
    (n : ℕ) (v : Num4) :
    runThrough (APFOne.Quarter.witnessLinks 1) (loopPow n) (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
      onlyAt ⟨0, 0, 0⟩ (twoPlusI^[n] (APFPaper6.MarkWorld.partOn true v)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have e : loopPow (n + 1) = loopWord ++ loopPow n := by
      simp [loopPow, List.replicate_succ, List.flatten_cons]
    rw [e, runThrough_append,
      with_the_link_the_loop_word_takes_every_field_to_two_plus_i_times_the_part_with_the_axis_at_the_origin]
    have h0 : onlyAt (⟨0, 0, 0⟩ : V3) (APFPaper6.MarkWorld.partOn true v) ⟨0, 0, 0⟩ =
        APFPaper6.MarkWorld.partOn true v := by simp [onlyAt]
    rw [h0]
    have h1 := ih (twoPlusI (APFPaper6.MarkWorld.partOn true (APFPaper6.MarkWorld.partOn true v)))
    have hpp : APFPaper6.MarkWorld.partOn true (APFPaper6.MarkWorld.partOn true v) =
        APFPaper6.MarkWorld.partOn true v := by simp [APFPaper6.MarkWorld.partOn]
    rw [hpp, partOn_true_twoPlusI_partOn_true] at h1
    rw [hpp, h1, Function.iterate_succ_apply]


open Complex in
theorem the_first_part_of_twoPlusI_is_two_plus_i_times_the_first_part (q : Num4) :
    APFSib.Place.cpart (twoPlusI q) 0 = (2 + I) * APFSib.Place.cpart q 0 := by
  apply Complex.ext
  · simp [APFSib.Place.cpart, twoPlusI]
  · simp [APFSib.Place.cpart, twoPlusI]; ring

open Complex in
theorem the_first_part_after_n_times_is_two_plus_i_to_the_n_times_the_first_part (n : ℕ) (q : Num4) :
    APFSib.Place.cpart (twoPlusI^[n] q) 0 = (2 + I) ^ n * APFSib.Place.cpart q 0 := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', the_first_part_of_twoPlusI_is_two_plus_i_times_the_first_part, ih, pow_succ]
    ring

open Complex in
theorem two_plus_i_squared_is_five_times_the_three_four_five_turn :
    (2 + I) ^ 2 = 5 * APFSib.ThreeFourFive.z := by
  rw [APFSib.ThreeFourFive.z]
  ring_nf
  rw [Complex.I_sq]
  ring

open Complex in
theorem norm_pow_sub_one_le (w : ℂ) (hw : ‖w‖ = 1) (j : ℕ) : ‖w ^ j - 1‖ ≤ j * ‖w - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : w ^ (j + 1) - 1 = w ^ j * (w - 1) + (w ^ j - 1) := by ring
    rw [e]
    calc ‖w ^ j * (w - 1) + (w ^ j - 1)‖ ≤ ‖w ^ j * (w - 1)‖ + ‖w ^ j - 1‖ := norm_add_le _ _
      _ ≤ ‖w - 1‖ + j * ‖w - 1‖ := by
          rw [norm_mul, norm_pow, hw, one_pow, one_mul]; linarith
      _ = ((j + 1 : ℕ) : ℝ) * ‖w - 1‖ := by push_cast; ring

open Complex in
theorem some_whole_number_count_of_the_three_four_five_turn_comes_near_every_turn_at_any_fineness
    (phi eps : ℝ) (he : 0 < eps) :
    ∃ n : ℕ, ‖APFSib.ThreeFourFive.z ^ n - exp (phi * I)‖ < eps := by
  set z := APFSib.ThreeFourFive.z
  obtain ⟨hunit, hdense⟩ :=
    APFSib.Circle.the_counts_of_the_three_four_five_turn_are_on_the_circle_and_come_near_every_point_at_any_fineness
  obtain ⟨m, hm⟩ := hdense phi (eps / 2) (by linarith)
  set d : ℝ := min 1 (eps / (2 * (|(m : ℝ)| + 1))) with hd
  have hdpos : 0 < d := by
    apply lt_min one_pos
    apply div_pos he
    have := abs_nonneg (m : ℝ)
    linarith
  have hd1 : d ≤ 1 := min_le_left _ _
  obtain ⟨k, t, ht0, htd, hk, hfirst⟩ :=
    APFSib.Circle.near_the_identity_the_counts_are_i_times_a_small_angle_to_first_order d hdpos hd1
  have hk1 : ‖z ^ k - 1‖ < d := by
    rw [hk]
    have h := APFSib.Circle.norm_exp_mul_I_sub_le t 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h
    rw [abs_of_pos ht0] at h
    linarith
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zpow_zero, sub_self, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hfirst
    nlinarith
  set K : ℕ := k.natAbs with hK
  have hKpos : 1 ≤ K := Int.natAbs_pos.2 hk0
  have hzK : ‖z ^ K - 1‖ < d := by
    rcases Int.natAbs_eq k with h | h
    · rw [← zpow_natCast, ← h]; exact hk1
    · have hz0 : z ^ k ≠ 0 := by
        intro h0; have := hunit k; rw [h0, norm_zero] at this; exact zero_ne_one this
      have e : z ^ (K : ℤ) = (z ^ k)⁻¹ := by
        rw [show (K : ℤ) = -k by omega, zpow_neg]
      have e2 : (z ^ k)⁻¹ - 1 = -((z ^ k - 1) / z ^ k) := by field_simp; ring
      rw [← zpow_natCast, e, e2, norm_neg, norm_div, hunit k, div_one]
      exact hk1
  have hzKunit : ‖z ^ K‖ = 1 := by rw [← zpow_natCast]; exact hunit _
  set j : ℕ := m.natAbs with hj
  have hN : 0 ≤ m + (j : ℤ) * K := by
    have h1 : (j : ℤ) ≤ (j : ℤ) * K := by
      have : (1 : ℤ) ≤ K := by exact_mod_cast hKpos
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
      nlinarith [hj0]
    have h2 : -m ≤ (j : ℤ) := by rw [hj]; omega
    linarith
  refine ⟨(m + (j : ℤ) * K).toNat, ?_⟩
  have ezN : z ^ (m + (j : ℤ) * K).toNat = z ^ m * (z ^ K) ^ j := by
    have hz0 : z ≠ 0 := by
      intro h0; have := APFSib.ThreeFourFive.norm_z; rw [← show z = APFSib.ThreeFourFive.z from rfl, h0,
        norm_zero] at this; exact zero_ne_one this
    rw [← zpow_natCast, Int.toNat_of_nonneg hN, zpow_add₀ hz0, ← pow_mul, ← zpow_natCast (z) (K * j)]
    push_cast
    ring_nf
  rw [ezN]
  have e : z ^ m * (z ^ K) ^ j - exp (phi * I) = z ^ m * ((z ^ K) ^ j - 1) + (z ^ m - exp (phi * I)) := by ring
  rw [e]
  have hjd : (j : ℝ) * d ≤ eps / 2 := by
    have hjm : (j : ℝ) = |(m : ℝ)| := by rw [hj, Nat.cast_natAbs, Int.cast_abs]
    have hdle : d ≤ eps / (2 * (|(m : ℝ)| + 1)) := min_le_right _ _
    have hpos : 0 < 2 * (|(m : ℝ)| + 1) := by have := abs_nonneg (m : ℝ); linarith
    rw [hjm]
    calc |(m : ℝ)| * d ≤ |(m : ℝ)| * (eps / (2 * (|(m : ℝ)| + 1))) :=
          mul_le_mul_of_nonneg_left hdle (abs_nonneg _)
      _ ≤ eps / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [abs_nonneg (m : ℝ)]
  calc ‖z ^ m * ((z ^ K) ^ j - 1) + (z ^ m - exp (phi * I))‖
      ≤ ‖z ^ m * ((z ^ K) ^ j - 1)‖ + ‖z ^ m - exp (phi * I)‖ := norm_add_le _ _
    _ = ‖(z ^ K) ^ j - 1‖ + ‖z ^ m - exp (phi * I)‖ := by rw [norm_mul, hunit m, one_mul]
    _ ≤ j * ‖z ^ K - 1‖ + ‖z ^ m - exp (phi * I)‖ := by
        linarith [norm_pow_sub_one_le (z ^ K) hzKunit j]
    _ < eps := by
        have : (j : ℝ) * ‖z ^ K - 1‖ ≤ j * d := mul_le_mul_of_nonneg_left hzK.le (Nat.cast_nonneg j)
        linarith


open Complex in
theorem with_the_link_the_loop_word_twice_n_times_over_turns_the_part_with_the_axis_by_n_counts_of_the_three_four_five_turn
    (n : ℕ) (v : Num4) :
    runThrough (APFOne.Quarter.witnessLinks 1) (loopPow (2 * n))
        (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true v)) =
      onlyAt ⟨0, 0, 0⟩ (twoPlusI^[2 * n] (APFPaper6.MarkWorld.partOn true v)) ∧
    APFSib.Place.cpart (twoPlusI^[2 * n] (APFPaper6.MarkWorld.partOn true v)) 0 =
      (5 : ℂ) ^ n * APFSib.ThreeFourFive.z ^ n * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0 := by
  refine ⟨with_the_link_the_loop_word_n_times_over_multiplies_the_part_with_the_axis_by_two_plus_i_n_times _ _, ?_⟩
  rw [the_first_part_after_n_times_is_two_plus_i_to_the_n_times_the_first_part, pow_mul,
    two_plus_i_squared_is_five_times_the_three_four_five_turn, mul_pow]

open Complex in
theorem at_even_links_the_loop_word_multiplies_the_part_with_the_axis_by_three_and_turns_nothing
    (ψ : V3 → Num4) :
    APFSib.Place.cpart (runThrough (APFOne.Quarter.witnessLinks 0) loopWord ψ ⟨0, 0, 0⟩) 0 =
      3 * APFSib.Place.cpart (ψ ⟨0, 0, 0⟩) 0 := by
  rw [at_even_links_the_loop_word_takes_every_field_to_three_times_the_part_with_the_axis_at_the_origin]
  apply Complex.ext <;> simp [APFSib.Place.cpart, onlyAt]

open Complex in
theorem with_the_link_the_loop_word_multiplies_the_part_with_the_axis_by_two_plus_i (ψ : V3 → Num4) :
    APFSib.Place.cpart (runThrough (APFOne.Quarter.witnessLinks 1) loopWord ψ ⟨0, 0, 0⟩) 0 =
      (2 + I) * APFSib.Place.cpart (ψ ⟨0, 0, 0⟩) 0 := by
  rw [with_the_link_the_loop_word_takes_every_field_to_two_plus_i_times_the_part_with_the_axis_at_the_origin]
  simp only [onlyAt, if_true, the_first_part_of_twoPlusI_is_two_plus_i_times_the_first_part]
  congr 1

theorem distinct_whole_number_counts_are_distinct_turns (n m : ℕ)
    (h : APFSib.ThreeFourFive.z ^ n = APFSib.ThreeFourFive.z ^ m) : n = m := by
  have h' : APFSib.ThreeFourFive.z ^ (n : ℤ) = APFSib.ThreeFourFive.z ^ (m : ℤ) := by
    rw [zpow_natCast, zpow_natCast]; exact h
  exact_mod_cast APFSib.Circle.distinct_counts_of_the_three_four_five_turn_are_distinct_turns _ _ h'

theorem the_turn_read_on_the_real_plane_has_trace_six_fifths :
    2 * APFSib.ThreeFourFive.z.re = 6 / 5 ∧ |2 * APFSib.ThreeFourFive.z.re| < 2 := by
  have h : APFSib.ThreeFourFive.z.re = 3 / 5 := by
    simp [APFSib.ThreeFourFive.z]
  rw [h]; norm_num [abs_of_pos]

theorem axesOf_append (l1 l2 : List OneStep) : axesOf (l1 ++ l2) = axesOf l1 ++ axesOf l2 := by
  simp [axesOf, List.filterMap_append]

theorem the_loop_words_ticks_follow_the_axes_the_contexts_give :
    axesOf loopWord = [1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0] := by decide

theorem the_loop_word_n_times_over_ticks_along_the_second_third_and_first_axes_in_turn (n : ℕ) :
    axesOf (loopPow n) = (List.replicate (4 * n) [1, 2, 0]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : loopPow (n + 1) = loopWord ++ loopPow n := by
      simp [loopPow, List.replicate_succ, List.flatten_cons]
    rw [e, axesOf_append, ih, the_loop_words_ticks_follow_the_axes_the_contexts_give,
      show 4 * (n + 1) = 4 + 4 * n by ring, List.replicate_add, List.flatten_append]
    rfl

open Complex in
/-- K3's clause 18 read to any fineness, in the one world of record at one link of count one. -/
theorem k3s_clause_18_to_any_fineness_in_the_one_world_of_record_at_one_link_of_count_one :
    -- the loop word acts on the part with the axis at the origin by 2 + i, and leaves nought elsewhere
    (∀ ψ : V3 → Num4, runThrough (APFOne.Quarter.witnessLinks 1) loopWord ψ =
      onlyAt ⟨0, 0, 0⟩ (twoPlusI (APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩)))) ∧
    (∀ ψ : V3 → Num4, APFSib.Place.cpart (runThrough (APFOne.Quarter.witnessLinks 1) loopWord ψ ⟨0, 0, 0⟩) 0 =
      (2 + I) * APFSib.Place.cpart (ψ ⟨0, 0, 0⟩) 0) ∧
    -- twice n times over, by five to the n times n counts of the three-four-five turn
    (∀ (n : ℕ) (v : Num4), APFSib.Place.cpart (twoPlusI^[2 * n] (APFPaper6.MarkWorld.partOn true v)) 0 =
      (5 : ℂ) ^ n * APFSib.ThreeFourFive.z ^ n * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0) ∧
    -- each count is on the circle, and some count comes nearer any turn than any fineness
    (∀ n : ℕ, ‖APFSib.ThreeFourFive.z ^ n‖ = 1) ∧
    (∀ (phi eps : ℝ), 0 < eps → ∃ n : ℕ, ‖APFSib.ThreeFourFive.z ^ n - exp (phi * I)‖ < eps) ∧
    -- distinct counts are distinct turns
    (∀ n m : ℕ, APFSib.ThreeFourFive.z ^ n = APFSib.ThreeFourFive.z ^ m → n = m) ∧
    -- at even links the same word turns nothing
    (∀ ψ : V3 → Num4, APFSib.Place.cpart (runThrough (APFOne.Quarter.witnessLinks 0) loopWord ψ ⟨0, 0, 0⟩) 0 =
      3 * APFSib.Place.cpart (ψ ⟨0, 0, 0⟩) 0) ∧
    -- the word's ticks run along the axes the contexts give
    (∀ n : ℕ, axesOf (loopPow n) = (List.replicate (4 * n) [1, 2, 0]).flatten) := by
  refine ⟨with_the_link_the_loop_word_takes_every_field_to_two_plus_i_times_the_part_with_the_axis_at_the_origin,
    with_the_link_the_loop_word_multiplies_the_part_with_the_axis_by_two_plus_i,
    fun n v => (with_the_link_the_loop_word_twice_n_times_over_turns_the_part_with_the_axis_by_n_counts_of_the_three_four_five_turn n v).2,
    fun n => ?_, some_whole_number_count_of_the_three_four_five_turn_comes_near_every_turn_at_any_fineness,
    distinct_whole_number_counts_are_distinct_turns,
    at_even_links_the_loop_word_multiplies_the_part_with_the_axis_by_three_and_turns_nothing,
    the_loop_word_n_times_over_ticks_along_the_second_third_and_first_axes_in_turn⟩
  rw [← zpow_natCast]
  exact APFSib.Circle.the_counts_of_the_three_four_five_turn_are_on_the_circle_and_come_near_every_point_at_any_fineness.1 _

end APFSib.Holonomy
