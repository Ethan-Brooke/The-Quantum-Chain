/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_two_copies_of_the_occupant_each_on_its_ring_modes_the_copies_knocks_agree_on_the_product_part_and_oppose_on_the_conjugate_and_their_own_readouts_cannot_tell_which_turned
title: Two copies of the occupant, each on its ring modes: the copies' knocks agree on the product part and oppose on
 the conjugate part, and their own readouts cannot tell which turned
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17: 06:26, "Yes, subsystems" (the K4 joint is two copies of the occupant, each its
 own subsystem); 06:36, "By this reading, everything is subsystems does that make sense?"; 06:38, "Yes, that feels
 better", to the two-level reading (modes of one copy add; copies compose) and to typing it. Built on the K2 readout's
 state (M maps to Re(x* M x)) on one copy's number over its ring modes (row 569's reading, one complex number per ring).
status: theorems on supplied definitions and Mathlib. The two parts of a raw pair of copies x, y are x yT (the product
 part) and x y* (the conjugate part); together they carry the sixteen real coordinates of the pair. Research under record
 196; no count change.
statement: in words. For two copies x, y, each a number over two ring modes:
 1. Copy 1's common knock (its whole number times i) turns both parts by i.
 2. Copy 2's common knock turns the product part by i and the conjugate part by -i.
 3. A product of the two copies' own K2 readings is half the real part of a form in the product part plus half the real
    part of a form in the conjugate part; no term mixes the two parts.
 4. Each form is unchanged when its part is turned by i or by -i; so every reading built from the copies' own readouts
    is blind to either copy's common knock.
 5. The conjugate part is copy 2 read the other way round: reading a number the other way round reverses its knock.
 6. The copies' own readouts see the conjugate part: on a pair of unit numbers the conjugate form is not nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber

set_option autoImplicit false

namespace APFSib.TwoCopies

open APFSib.K2Readout Matrix Complex

/-- 1. Copy 1's common knock turns both parts by i. -/
theorem the_first_copys_common_knock_turns_both_parts_by_i (x y : Fin 2 → ℂ) :
    vecMulVec ((I : ℂ) • x) y = (I : ℂ) • vecMulVec x y ∧
      vecMulVec ((I : ℂ) • x) (star y) = (I : ℂ) • vecMulVec x (star y) := by
  constructor <;> (ext i j; simp [vecMulVec_apply, mul_assoc])

/-- 2. Copy 2's common knock turns the product part by i and the conjugate part by -i. -/
theorem the_second_copys_common_knock_turns_the_product_part_by_i_and_the_conjugate_part_by_minus_i
    (x y : Fin 2 → ℂ) :
    vecMulVec x ((I : ℂ) • y) = (I : ℂ) • vecMulVec x y ∧
      vecMulVec x (star ((I : ℂ) • y)) = (-I : ℂ) • vecMulVec x (star y) := by
  constructor
  · ext i j
    simp [vecMulVec_apply]
    ring
  · ext i j
    simp [vecMulVec_apply, Complex.conj_I]
    ring

/-- 3. A product of the two copies' own K2 readings splits into a form in the product part and a form in the
conjugate part, with no term mixing them. -/
theorem a_product_of_the_copies_own_readings_splits_into_the_two_parts (x y : Fin 2 → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    state x M * state y N =
      (∑ i, ∑ j, ∑ k, ∑ l, star (vecMulVec x y i k) * vecMulVec x y j l * M i j * N k l).re / 2 +
      (∑ i, ∑ j, ∑ k, ∑ l, star (vecMulVec x (star y) i k) * vecMulVec x (star y) j l * M i j *
        star (N k l)).re / 2 := by
  have key : ∀ a b : ℂ, a.re * b.re = (a * b).re / 2 + (a * star b).re / 2 := by
    intro a b
    simp [Complex.mul_re]
    ring
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
  rw [key]
  congr 2
  · simp [dotProduct, mulVec, Fin.sum_univ_two, vecMulVec_apply]
    ring
  · simp [dotProduct, mulVec, Fin.sum_univ_two, vecMulVec_apply]
    ring

/-- 4. Each form is unchanged when its part is turned by a unit c with c* c = 1, as i and -i are. -/
theorem each_form_is_unchanged_when_its_part_is_turned_by_i_or_minus_i (P M N : Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℂ) (hc : star c * c = 1) :
    (∑ i, ∑ j, ∑ k, ∑ l, star ((c • P) i k) * (c • P) j l * M i j * N k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, star (P i k) * P j l * M i j * N k l := by
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
  have h : ∀ i j k l, star c * star (P i k) * (c * P j l) * M i j * N k l =
      star (P i k) * P j l * M i j * N k l := by
    intro i j k l
    calc star c * star (P i k) * (c * P j l) * M i j * N k l
        = (star c * c) * (star (P i k) * P j l * M i j * N k l) := by ring
      _ = star (P i k) * P j l * M i j * N k l := by rw [hc, one_mul]
  simp only [h]

/-- 4. i and -i are such units. -/
theorem i_and_minus_i_are_turns_that_keep_every_form :
    star (I : ℂ) * I = 1 ∧ star (-I : ℂ) * (-I) = 1 := by
  constructor <;> simp [Complex.conj_I]

/-- 5. Reading a number the other way round reverses its knock. -/
theorem reading_a_number_the_other_way_round_reverses_its_knock (y : Fin 2 → ℂ) :
    star ((I : ℂ) • y) = (-I : ℂ) • star y := by
  ext k
  simp [Complex.conj_I]

/-- 6. The copies' own readouts see the conjugate part. -/
theorem the_copies_own_readouts_see_the_conjugate_part :
    (∑ i, ∑ j, ∑ k, ∑ l, star (vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0]) i k) *
      vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0]) j l * (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
        star ((Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) k l)) ≠ 0 := by
  simp [Fin.sum_univ_two, vecMulVec_apply, Matrix.single_apply]

end APFSib.TwoCopies
