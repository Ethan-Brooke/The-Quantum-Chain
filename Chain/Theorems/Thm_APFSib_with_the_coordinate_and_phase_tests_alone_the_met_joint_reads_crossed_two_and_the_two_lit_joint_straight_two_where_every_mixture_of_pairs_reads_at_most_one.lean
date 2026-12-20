/-
APF Foundation Ledger — private research, Sib
name: APFSib_with_the_coordinate_and_phase_tests_alone_the_met_joint_reads_crossed_two_and_the_two_lit_joint_straight_two_where_every_mixture_of_pairs_reads_at_most_one
title: With the coordinate and phase tests alone, the met joint reads crossed two and the two-lit joint straight two, where every mixture of pairs reads at most one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 11:35). Sib 623 section 4. Seeker 312 (coordinate selections; the phase test).
 The sums-of-pairs packet (Closet 50240d3), the held-meeting packet (Closet c62f8ea) and this seat's locality packet.
status: theorems on supplied definitions and on the three packets named.
statement:
 1. Twice the coordinate test less the unit is Z. The unit less twice the phase test is Y. The phase test reads on
    a member half the size of its first ring plus i times its second.
 2. A member's reading of Y is yv. A unit member's readings of Z and Y lie in the unit disc.
 3. On a pair the crossed sum is yv x zv y + zv x yv y and the straight sum is zv x zv y - yv x yv y; for unit members
    both are at most one, and so for every mixture of pairs, and for every pair and mixture of pairs of the other
    sheet.
 4. The met joint (the held meeting of two flat members) reads crossed two. The two-lit joint reads straight two.
    So each reads as no mixture of pairs, on the coordinate and phase tests alone.
 5. Any two joint tests that read on pairs as phase-and-coordinate and coordinate-and-phase give the met joint two.
 6. The bound one is reached by a pair. Two flat members read crossed nought before they meet, and the held step
    takes them to crossed two: a test of the meeting on the coordinate and phase tests alone.
note: The fourteen-fifths scores of the earlier packets used the settings (3Z + 4X)/5 and (3Z - 4X)/5 and their
 turns, which no seat has executed natively. For the verdict "no mixture of pairs" they are not needed: Z is the
 coordinate test made signed, Y is the phase test made signed, and the crossed sum (Y with Z, plus Z with Y) of the
 held meeting of two flat members is two where every mixture of pairs gives at most one. This is a witness under
 the K2 reading of each member, which is also the ground of the fourteen-fifths bound proved here for mixtures of
 pairs; it is not a test against every hidden-variable account, which the fourteen fifths, taken with no K2
 reading of the members, would be. Still owed: the coordinate and phase tests executed on each member at the joint
 natively, a weight read as a probability, and a native meeting of two reference-prepared receivers at one place
 with one heading. No count change is claimed. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheCoordinateTestThePhaseTestAMembersReadingOfYAndTheCrossedAndStraightSums
import Theorems.Thm_APFSib_on_sums_of_pairs_steps_and_tests_that_act_on_pairs_member_by_member_are_Kronecker_so_the_fourteen_fifths_scores_need_no_further_input_and_real_members_would_not_fix_the_test

set_option autoImplicit false

namespace APFSib.NativeTests

open Matrix Complex APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.Locality APFSib.HoldWorld
open scoped Kronecker

/-- 1. Twice the coordinate test less the unit is Z. -/
theorem the_signed_coordinate_test_is_Z : (2 : ℂ) • Q0 - 1 = Zm := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [Q0, Zm]; try norm_num)

/-- 1. The unit less twice the phase test is Y. -/
theorem the_signed_phase_test_is_Y : 1 - (2 : ℂ) • Pph = Ym := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pph, Ym] <;> ring

/-- 1. The phase test reads half the size of the first ring plus i times the second. -/
theorem the_phase_test_reads_half_the_size_of_the_first_ring_plus_i_times_the_second (x : Fin 2 → ℂ) :
    lread x Pph = ((Complex.normSq (x 0 + I * x 1) / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [lread, Pph, dotProduct, mulVec, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im] <;> ring

/-- 2. A member's reading of Y. -/
theorem a_members_reading_of_Y (x : Fin 2 → ℂ) : lread x Ym = (yv x : ℂ) := by
  apply Complex.ext <;> simp [lread, Ym, yv, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re,
    Complex.mul_im] <;> ring

/-- 2. A unit member's readings of Z and Y lie in the unit disc. -/
theorem a_unit_members_readings_of_Z_and_Y_lie_in_the_unit_disc (x : Fin 2 → ℂ)
    (hx : APFSib.K2Readout.state x 1 = 1) : zv x ^ 2 + yv x ^ 2 ≤ 1 := by
  rw [a_member_reads_the_unit_as_its_sum_of_squares] at hx
  have key : (zv x ^ 2 + yv x ^ 2) + xv x ^ 2
      = ((x 0).re^2 + (x 0).im^2 + (x 1).re^2 + (x 1).im^2) ^ 2 := by
    simp only [zv, xv, yv]; ring
  rw [hx] at key
  nlinarith [sq_nonneg (xv x)]

/-- 3. Two points of the unit disc, crossed and straight. -/
theorem two_points_of_the_unit_disc (a b p q : ℝ) (h1 : a ^ 2 + b ^ 2 ≤ 1) (h2 : p ^ 2 + q ^ 2 ≤ 1) :
    b * p + a * q ≤ 1 ∧ a * p - b * q ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (b - p), sq_nonneg (a - q)]
  · nlinarith [sq_nonneg (a - p), sq_nonneg (b + q)]

/-- 3. The crossed sum of a pair. -/
theorem the_crossed_sum_of_a_pair (x y : Fin 2 → ℂ) :
    crossed (pair x y) = yv x * zv y + zv x * yv y := by
  simp only [crossed, on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
    a_members_reading_of_Y, a_members_reading_of_Z]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

/-- 3. The straight sum of a pair. -/
theorem the_straight_sum_of_a_pair (x y : Fin 2 → ℂ) :
    straight (pair x y) = zv x * zv y - yv x * yv y := by
  simp only [straight, on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
    a_members_reading_of_Y, a_members_reading_of_Z]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- 3. A pair of unit members gives at most one, crossed and straight. -/
theorem a_pair_of_unit_members_gives_at_most_one (x y : Fin 2 → ℂ)
    (hx : APFSib.K2Readout.state x 1 = 1) (hy : APFSib.K2Readout.state y 1 = 1) :
    crossed (pair x y) ≤ 1 ∧ straight (pair x y) ≤ 1 := by
  rw [the_crossed_sum_of_a_pair, the_straight_sum_of_a_pair]
  exact two_points_of_the_unit_disc _ _ _ _ (a_unit_members_readings_of_Z_and_Y_lie_in_the_unit_disc x hx)
    (a_unit_members_readings_of_Z_and_Y_lie_in_the_unit_disc y hy)

/-- 3. Every mixture of pairs gives at most one, crossed and straight. -/
theorem every_mixture_of_pairs_gives_at_most_one {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1)
    (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixCrossed w xs ys ≤ 1 ∧ mixStraight w xs ys ≤ 1 := by
  have ec : mixCrossed w xs ys = ∑ i, w i * crossed (pair (xs i) (ys i)) := by
    simp only [mixCrossed, mixRead, crossed, Complex.add_re, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have es : mixStraight w xs ys = ∑ i, w i * straight (pair (xs i) (ys i)) := by
    simp only [mixStraight, mixRead, straight, Complex.sub_re, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [ec, es]
  constructor
  · calc ∑ i, w i * crossed (pair (xs i) (ys i)) ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (a_pair_of_unit_members_gives_at_most_one _ _ (hx i) (hy i)).1 (hw i)
      _ = 1 := by rw [← Finset.sum_mul, hs, one_mul]
  · calc ∑ i, w i * straight (pair (xs i) (ys i)) ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (a_pair_of_unit_members_gives_at_most_one _ _ (hx i) (hy i)).2 (hw i)
      _ = 1 := by rw [← Finset.sum_mul, hs, one_mul]

/-- 3. A conjugated unit member is a unit member. -/
theorem a_conjugated_unit_member_is_a_unit_member (y : Fin 2 → ℂ) (hy : APFSib.K2Readout.state y 1 = 1) :
    APFSib.K2Readout.state (star y) 1 = 1 := by
  rw [a_member_reads_the_unit_as_its_sum_of_squares] at hy ⊢
  simpa using hy

/-- 3. Every mixture of pairs of the other sheet gives at most one, crossed and straight. -/
theorem every_mixture_of_other_sheet_pairs_gives_at_most_one {k : ℕ} (w : Fin k → ℝ)
    (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    ∑ i, w i * crossed (pairC (xs i) (ys i)) ≤ 1 ∧ ∑ i, w i * straight (pairC (xs i) (ys i)) ≤ 1 := by
  have e : ∀ i, pairC (xs i) (ys i) = pair (xs i) (star (ys i)) := fun i => rfl
  simp only [e]
  have b := fun i => a_pair_of_unit_members_gives_at_most_one (xs i) (star (ys i)) (hx i)
    (a_conjugated_unit_member_is_a_unit_member (ys i) (hy i))
  constructor
  · calc ∑ i, w i * crossed (pair (xs i) (star (ys i))) ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i).1 (hw i)
      _ = 1 := by rw [← Finset.sum_mul, hs, one_mul]
  · calc ∑ i, w i * straight (pair (xs i) (star (ys i))) ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i).2 (hw i)
      _ = 1 := by rw [← Finset.sum_mul, hs, one_mul]

/-- 4. The met joint is held by Y with Z. -/
theorem Y_with_Z_holds_the_met_joint : (Ym ⊗ₖ Zm) *ᵥ met = met := by
  funext p; rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply, met, Ym, Zm] <;>
    first | (ring_nf; done) | linear_combination (-(c ^ 2)) * Complex.I_sq

/-- 4. The met joint is held by Z with Y. -/
theorem Z_with_Y_holds_the_met_joint : (Zm ⊗ₖ Ym) *ᵥ met = met := by
  funext p; rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply, met, Ym, Zm] <;>
    first | (ring_nf; done) | linear_combination (-(c ^ 2)) * Complex.I_sq

/-- 4. The met joint reads the unit as one. -/
theorem the_met_joint_reads_itself_as_one : star met ⬝ᵥ met = 1 := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, met, Pi.star_apply]
  apply Complex.ext <;> simp [c, Complex.mul_re, Complex.mul_im] <;> norm_num

/-- 4. The met joint reads crossed two. -/
theorem the_met_joint_reads_crossed_two : crossed met = 2 := by
  simp only [crossed, jread, Y_with_Z_holds_the_met_joint, Z_with_Y_holds_the_met_joint,
    the_met_joint_reads_itself_as_one]
  norm_num

/-- 4. The two-lit joint reads straight two. -/
theorem the_two_lit_joint_reads_straight_two : straight bell = 2 := by
  simp only [straight, the_two_lit_joint_reads_on_its_lit_corners, lit_value_squared, kroneckerMap_apply, Zm, Ym]
  simp
  norm_num

/-- 4. So, on the coordinate and phase tests alone, the met joint and the two-lit joint read as no mixture of
pairs. -/
theorem so_on_the_coordinate_and_phase_tests_alone_both_joints_read_as_no_mixture_of_pairs {k : ℕ}
    (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixCrossed w xs ys < crossed met ∧ mixStraight w xs ys < straight bell := by
  obtain ⟨h1, h2⟩ := every_mixture_of_pairs_gives_at_most_one w xs ys hw hs hx hy
  rw [the_met_joint_reads_crossed_two, the_two_lit_joint_reads_straight_two]
  constructor <;> linarith

/-- 5. Any two joint tests that read on pairs as phase-and-coordinate, crossed, give the met joint two. -/
theorem any_two_joint_tests_reading_on_pairs_as_phase_and_coordinate_crossed_give_the_met_joint_two
    (E1 E2 : Matrix J J ℂ) (h1 : TestOnPairs E1 Ym Zm) (h2 : TestOnPairs E2 Zm Ym) :
    (jread met E1 + jread met E2).re = 2 := by
  rw [a_test_on_pairs_is_Kronecker E1 _ _ h1, a_test_on_pairs_is_Kronecker E2 _ _ h2]
  exact the_met_joint_reads_crossed_two

/-- 6. The bound one is reached by a pair: the member (c, ic) with the member (1, 0). -/
theorem the_bound_one_is_reached_by_a_pair : crossed (pair ![c, I * c] ![1, 0]) = 1 := by
  rw [the_crossed_sum_of_a_pair]
  simp [yv, zv, c]
  norm_num

/-- 6. Two flat members, before they meet, read crossed nought. -/
theorem two_flat_members_before_they_meet_read_crossed_nought : crossed (pair flat flat) = 0 := by
  rw [the_crossed_sum_of_a_pair]
  simp only [yv, zv, flat]
  ring

/-- 6. So the held step takes two flat members from crossed nought to crossed two, on the coordinate and phase
tests alone. -/
theorem so_the_held_step_takes_two_flat_members_from_crossed_nought_to_crossed_two :
    crossed (pair flat flat) = 0 ∧ crossed (qturn2 *ᵥ pair flat flat) = 2 := by
  refine ⟨two_flat_members_before_they_meet_read_crossed_nought, ?_⟩
  rw [the_held_meeting_takes_two_flat_members_to_the_met_joint, the_met_joint_reads_crossed_two]

end APFSib.NativeTests
