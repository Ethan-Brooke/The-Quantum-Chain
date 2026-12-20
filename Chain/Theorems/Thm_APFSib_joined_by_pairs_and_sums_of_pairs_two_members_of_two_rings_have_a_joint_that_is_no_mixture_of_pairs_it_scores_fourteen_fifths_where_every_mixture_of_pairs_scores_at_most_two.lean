/-
APF Foundation Ledger — private research, Sib
name: APFSib_joined_by_pairs_and_sums_of_pairs_two_members_of_two_rings_have_a_joint_that_is_no_mixture_of_pairs_it_scores_fourteen_fifths_where_every_mixture_of_pairs_scores_at_most_two
title: Joined by pairs and sums of pairs, two members of two rings have a joint that is no mixture of pairs: it scores fourteen fifths where every mixture of pairs scores at most two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (10:28, "then let's find entanglement"). P10 (20 Nov 00:55), read ring by ring for members
 of two numbers. Seekers 312 and 313. The K2 reading (`APFSib.K2Readout.state`).
status: theorems on supplied definitions and on the K2 reading.
statement:
 1. A pair shares the quarter turn: turning the first member is turning the second. The other sheet turns them
    opposite ways.
 2. The joint's reading of a first-member effect beside a second-member effect, on a pair, is the product of the
    members' readings.
 3. The joint's reading is the K2 reading on four rings, relabelled.
 4. The two-lit joint is a sum of two pairs, reads the unit as one (on four rings too), and is no pair.
 5. The four settings are two-outcome measurements: each is self-adjoint and squares to the unit.
 6. The two-lit joint scores 14/5 on the four settings.
 7. A unit member's readings of Z and X lie in the unit disc; four numbers between minus one and one score at most
    two; so every pair of unit members, and every mixture of such pairs, scores at most two.
 8. So the two-lit joint's readings on the four settings are those of no mixture of pairs.
note: "Pairs and sums of such pairs" with the shared turn, read ring by ring, is the complex tensor product. For
 members of one number each, every sum of pairs is a pair, and the clause "sums of such pairs" is idle; for members
 of two numbers it allows joints that are no pair. That reading of P10 for members of several numbers is this
 seat's, and is flagged. The score 14/5 is the CHSH bound's violation; Tsirelson's bound is 2√2 ≈ 2.83. What is NOT
 shown: that any receiver or occupant prepares the two-lit joint, executes the four settings, or keeps the two
 members at two places; that a weight is a probability (313's two premises would be needed); that a local effect
 acts as Kronecker with the unit; the far end's item (v), composites. No count change is claimed. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_TwoMembersOfTwoRingsJoinedByPairsAndSumsOfPairsTheTwoLitJointAndFourSettings

set_option autoImplicit false

namespace APFSib.SumsOfPairs

open Matrix Complex
open scoped Kronecker

/-- 1. A pair shares the quarter turn. -/
theorem a_pair_shares_the_quarter_turn (x y : Fin 2 → ℂ) : pair (I • x) y = pair x (I • y) := by
  funext p; simp [pair]; ring

/-- 1. The other sheet turns the two members opposite ways. -/
theorem the_other_sheet_turns_the_two_members_opposite_ways (x y : Fin 2 → ℂ) :
    pairC (I • x) y = I • pairC x y ∧ pairC x (I • y) = -(I • pairC x y) := by
  constructor <;> funext p <;> simp [pairC] <;> ring

/-- 2. On a pair, the reading of a first-member effect beside a second-member effect is the product. -/
theorem on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings
    (x y : Fin 2 → ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    jread (pair x y) (A ⊗ₖ B) = lread x A * lread y B := by
  simp only [jread, lread, pair, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Pi.star_apply, star_mul']
  ring

/-- 3. The joint's reading is the K2 reading on four rings, relabelled. -/
theorem the_joint_reading_is_the_K2_reading_on_four_rings (v : J → ℂ) (M : Matrix J J ℂ) :
    APFSib.K2Readout.state (fun k => v (finProdFinEquiv.symm k))
      (Matrix.reindex finProdFinEquiv finProdFinEquiv M) = (jread v M).re := by
  simp only [APFSib.K2Readout.state, APFSib.K2Readout.twoEnded, LinearMap.coe_mk, AddHom.coe_mk,
    jread, dotProduct, mulVec, reindex_apply, submatrix_apply, Pi.star_apply]
  congr 1

theorem lit_value_squared : star c * c = 1 / 2 := by
  apply Complex.ext <;> simp [c, Complex.mul_re, Complex.mul_im] <;> norm_num

theorem the_two_lit_joint_reads_on_its_lit_corners (M : Matrix J J ℂ) :
    jread bell M = star c * c * (M (0,0) (0,0) + M (0,0) (1,1) + M (1,1) (0,0) + M (1,1) (1,1)) := by
  simp only [jread, bell, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply]
  simp
  ring

/-- 4. The two-lit joint is a sum of two pairs. -/
theorem the_two_lit_joint_is_a_sum_of_two_pairs :
    bell = c • (pair (Pi.single 0 1) (Pi.single 0 1) + pair (Pi.single 1 1) (Pi.single 1 1)) := by
  funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [bell, pair]

/-- 4. The two-lit joint reads the unit as one. -/
theorem the_two_lit_joint_reads_the_unit_as_one : jread bell 1 = 1 := by
  rw [the_two_lit_joint_reads_on_its_lit_corners, lit_value_squared]; simp; norm_num

/-- 4. On four rings too: the two-lit joint is a state of the four-ring fragment. -/
theorem on_four_rings_the_two_lit_joint_reads_the_unit_as_one :
    APFSib.K2Readout.state (fun k => bell (finProdFinEquiv.symm k)) 1 = 1 := by
  have h := the_joint_reading_is_the_K2_reading_on_four_rings bell 1
  rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv, the_two_lit_joint_reads_the_unit_as_one] at h
  simpa using h

/-- 4. The two-lit joint is no pair. -/
theorem the_two_lit_joint_is_no_pair : ¬ ∃ x y : Fin 2 → ℂ, pair x y = bell := by
  rintro ⟨x, y, h⟩
  have h00 : x 0 * y 0 = c := by simpa [pair, bell] using congrFun h (0,0)
  have h11 : x 1 * y 1 = c := by simpa [pair, bell] using congrFun h (1,1)
  have h01 : x 0 * y 1 = 0 := by simpa [pair, bell] using congrFun h (0,1)
  have h10 : x 1 * y 0 = 0 := by simpa [pair, bell] using congrFun h (1,0)
  have e : (x 0 * y 0) * (x 1 * y 1) = (x 0 * y 1) * (x 1 * y 0) := by ring
  rw [h00, h11, h01, h10] at e
  have hcc : c * c = 0 := by simpa using e
  have hc : c ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [c] at this
  exact hc (mul_self_eq_zero.mp hcc)

/-- 5. The four settings are two-outcome measurements. -/
theorem the_four_settings_are_self_adjoint_and_square_to_the_unit :
    Zm * Zm = 1 ∧ Xm * Xm = 1 ∧ B0 * B0 = 1 ∧ B1 * B1 = 1 ∧
    Zmᴴ = Zm ∧ Xmᴴ = Xm ∧ B0ᴴ = B0 ∧ B1ᴴ = B1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Zm, Xm, B0, B1, Matrix.mul_apply, Fin.sum_univ_two] <;> try norm_num

/-- 6. The two-lit joint scores fourteen fifths. -/
theorem the_two_lit_joint_scores_fourteen_fifths : chsh bell = 14 / 5 := by
  simp only [chsh, the_two_lit_joint_reads_on_its_lit_corners, lit_value_squared, kroneckerMap_apply,
    Zm, Xm, B0, B1]
  simp
  norm_num

theorem a_member_reads_the_unit_as_its_sum_of_squares (x : Fin 2 → ℂ) :
    APFSib.K2Readout.state x 1 = (x 0).re^2 + (x 0).im^2 + (x 1).re^2 + (x 1).im^2 := by
  simp [APFSib.K2Readout.state, APFSib.K2Readout.twoEnded, dotProduct, Fin.sum_univ_two,
    Complex.mul_re]
  ring

theorem a_members_reading_of_Z (x : Fin 2 → ℂ) : lread x Zm = (zv x : ℂ) := by
  apply Complex.ext <;> simp [lread, Zm, zv, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re,
    Complex.mul_im, pow_two] <;> ring

theorem a_members_reading_of_X (x : Fin 2 → ℂ) : lread x Xm = (xv x : ℂ) := by
  apply Complex.ext <;> simp [lread, Xm, xv, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re,
    Complex.mul_im] <;> ring

theorem a_members_reading_of_B0 (x : Fin 2 → ℂ) :
    lread x B0 = (((3 * zv x + 4 * xv x) / 5 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [lread, B0, zv, xv, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re,
    Complex.mul_im, pow_two] <;> ring

theorem a_members_reading_of_B1 (x : Fin 2 → ℂ) :
    lread x B1 = (((3 * zv x - 4 * xv x) / 5 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [lread, B1, zv, xv, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re,
    Complex.mul_im, pow_two] <;> ring

/-- 7. A unit member's readings of Z and X lie in the unit disc. -/
theorem a_unit_members_readings_of_Z_and_X_lie_in_the_unit_disc (x : Fin 2 → ℂ)
    (hx : APFSib.K2Readout.state x 1 = 1) : zv x ^ 2 + xv x ^ 2 ≤ 1 := by
  rw [a_member_reads_the_unit_as_its_sum_of_squares] at hx
  have key : (zv x ^ 2 + xv x ^ 2) + 4 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re) ^ 2
      = ((x 0).re^2 + (x 0).im^2 + (x 1).re^2 + (x 1).im^2) ^ 2 := by
    simp only [zv, xv]; ring
  rw [hx] at key
  nlinarith [sq_nonneg ((x 0).re * (x 1).im - (x 0).im * (x 1).re)]

/-- 7. Four numbers between minus one and one score at most two. -/
theorem four_numbers_between_minus_one_and_one_score_at_most_two (a0 a1 b0 b1 : ℝ)
    (h0 : |a0| ≤ 1) (h1 : |a1| ≤ 1) (h2 : |b0| ≤ 1) (h3 : |b1| ≤ 1) :
    a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 ≤ 2 := by
  rw [abs_le] at h0 h1 h2 h3
  have e1 : a0 * (b0 + b1) ≤ |b0 + b1| := by
    calc a0 * (b0 + b1) ≤ |a0 * (b0 + b1)| := le_abs_self _
      _ = |a0| * |b0 + b1| := abs_mul _ _
      _ ≤ 1 * |b0 + b1| := by gcongr; exact abs_le.mpr h0
      _ = |b0 + b1| := one_mul _
  have e2 : a1 * (b0 - b1) ≤ |b0 - b1| := by
    calc a1 * (b0 - b1) ≤ |a1 * (b0 - b1)| := le_abs_self _
      _ = |a1| * |b0 - b1| := abs_mul _ _
      _ ≤ 1 * |b0 - b1| := by gcongr; exact abs_le.mpr h1
      _ = |b0 - b1| := one_mul _
  have e3 : |b0 + b1| + |b0 - b1| ≤ 2 := by
    rcases abs_cases (b0 + b1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (b0 - b1) with ⟨k, _⟩ | ⟨k, _⟩ <;>
      rw [h, k] <;> linarith [h2.1, h2.2, h3.1, h3.2]
  nlinarith [e1, e2, e3]

theorem the_score_of_a_pair (x y : Fin 2 → ℂ) :
    chsh (pair x y) = zv x * ((3 * zv y + 4 * xv y) / 5) + zv x * ((3 * zv y - 4 * xv y) / 5)
      + xv x * ((3 * zv y + 4 * xv y) / 5) - xv x * ((3 * zv y - 4 * xv y) / 5) := by
  simp only [chsh, on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
    a_members_reading_of_Z, a_members_reading_of_X, a_members_reading_of_B0, a_members_reading_of_B1]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- 7. Every pair of unit members scores at most two. -/
theorem every_pair_of_unit_members_scores_at_most_two (x y : Fin 2 → ℂ)
    (hx : APFSib.K2Readout.state x 1 = 1) (hy : APFSib.K2Readout.state y 1 = 1) :
    chsh (pair x y) ≤ 2 := by
  rw [the_score_of_a_pair]
  have bx := a_unit_members_readings_of_Z_and_X_lie_in_the_unit_disc x hx
  have byy := a_unit_members_readings_of_Z_and_X_lie_in_the_unit_disc y hy
  apply four_numbers_between_minus_one_and_one_score_at_most_two
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (xv x)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (zv x)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (4 * zv y - 3 * xv y)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (4 * zv y + 3 * xv y)]

/-- 7. Every mixture of pairs of unit members scores at most two. -/
theorem every_mixture_of_pairs_scores_at_most_two {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1)
    (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) : mixChsh w xs ys ≤ 2 := by
  have e : mixChsh w xs ys = ∑ i, w i * chsh (pair (xs i) (ys i)) := by
    simp only [mixChsh, mixRead, chsh, Complex.add_re, Complex.sub_re, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  calc ∑ i, w i * chsh (pair (xs i) (ys i)) ≤ ∑ i, w i * 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (every_pair_of_unit_members_scores_at_most_two _ _ (hx i) (hy i)) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, hs, one_mul]

/-- 8. So the two-lit joint's readings on the four settings are those of no mixture of pairs. -/
theorem so_the_two_lit_joint_reads_as_no_mixture_of_pairs {k : ℕ} (w : Fin k → ℝ)
    (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixChsh w xs ys < chsh bell := by
  rw [the_two_lit_joint_scores_fourteen_fifths]
  have := every_mixture_of_pairs_scores_at_most_two w xs ys hw hs hx hy
  linarith

end APFSib.SumsOfPairs
