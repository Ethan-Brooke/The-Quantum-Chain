/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_on_the_occupants_two_rings_K2s_states_read_the_coherence_turned_oppositely_by_the_two_ring_knocks_blind_to_the_common_knock_and_not_the_product
title: On the occupant's two rings, K2's states read the coherence, turned oppositely by the two ring knocks, blind to
 the common knock, and not the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 06:08 Pacific: "Yes", to putting K2's two-ended score (record 165: K2's readout
 algebra is read on the raw form; the two-ended scores are readings of the raw form) through Seeker 231's sharing test,
 as a reading of the K4 joint defined without pairOf. The author, 06:05: "its not a ruling - see seekers latest". Built
 on the K2 readout's two-ended score and state (Def_APFSib_K2ReadoutTwoEndedScores...) and the ring knock D k (row 569's
 reading of one occupant on n rings, one complex number per ring).
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words. For the occupant's number on two rings, x in C^2, and K2's state at x (M maps to Re(x* M x)):
 1. On the corner matrix E01, the state after knocking ring 0 is minus the state after knocking ring 1.
 2. At x = (1, i) the two are 1 and -1: the K2 state tells which ring was knocked.
 3. The common knock (every ring knocked, the whole number times i) leaves every state as it was.
 4. The product of the two rings' numbers is not a reading of the K2 state: the common knock reverses it and leaves
    the state. So the K2 states read the coherence of the two rings (one times the other's conjugate) and fail
    Seeker 231's sharing test.
 5. On whole Gaussian numbers, the coherence of the two rings (the first's conjugate times the second) is the
    conjugate of record 152's conjugate reading of their raw pair: the component that Seeker 231 shows the double
    knock keeps, where sharing needs it reversed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore

set_option autoImplicit false

namespace APFSib.K2OnTwoRings

open APFSib.K2Readout APFOccupant.RingWords Matrix Complex

/-- 1. On the corner matrix, the state after knocking ring 0 is minus the state after knocking ring 1. -/
theorem the_state_on_the_corner_after_knocking_ring_0_is_minus_that_after_knocking_ring_1 (x : Fin 2 → ℂ) :
    state (D 0 *ᵥ x) (Matrix.single 0 1 1) = -state (D 1 *ᵥ x) (Matrix.single 0 1 1) := by
  simp [state, twoEnded, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.diagonal_apply, Function.update_apply]
  ring

/-- 2. At x = (1, i) the two states on the corner are 1 and -1. -/
theorem at_one_and_i_the_K2_state_tells_which_ring_was_knocked :
    state (D 0 *ᵥ ![1, I]) (Matrix.single 0 1 1) = 1 ∧ state (D 1 *ᵥ ![1, I]) (Matrix.single 0 1 1) = -1 := by
  constructor <;> simp [state, twoEnded, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.diagonal_apply, Function.update_apply]

/-- 3. The common knock leaves every state as it was. -/
theorem the_common_knock_leaves_every_state (x : Fin 2 → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    state ((I : ℂ) • x) M = state x M := by
  have hs : star ((I : ℂ) • x) = (-I : ℂ) • star x := by
    ext k
    simp [Complex.conj_I]
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_smul, hs, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- 4. The product of the two rings' numbers is not a reading of the K2 state. -/
theorem the_product_of_the_two_rings_numbers_is_not_a_reading_of_the_K2_state (x : Fin 2 → ℂ)
    (hx : x 0 * x 1 ≠ 0) :
    (∀ M, state ((I : ℂ) • x) M = state x M) ∧ ((I : ℂ) • x) 0 * ((I : ℂ) • x) 1 ≠ x 0 * x 1 := by
  refine ⟨the_common_knock_leaves_every_state x, ?_⟩
  intro h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have e : (I * x 0) * (I * x 1) = -(x 0 * x 1) := by
    rw [show (I * x 0) * (I * x 1) = (I * I) * (x 0 * x 1) by ring, Complex.I_mul_I, neg_one_mul]
  rw [e] at h
  have : x 0 * x 1 = 0 := by
    have h2 : (2 : ℂ) * (x 0 * x 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3
  exact hx this

/-- 5. The coherence of the two rings is the conjugate of the conjugate reading of their raw pair. -/
theorem the_coherence_of_the_two_rings_is_the_conjugate_of_the_conjugate_reading_of_their_raw_pair
    (z w : GaussianInt) :
    star (z : ℂ) * (w : ℂ) = star ((APFSib.JointSheets.conjReading (APFSib.JointSheets.pairM z w) : GaussianInt) : ℂ) := by
  have h1 : APFSib.JointSheets.conjReading (APFSib.JointSheets.pairM z w) =
      ⟨z.re * w.re + z.im * w.im, z.im * w.re - z.re * w.im⟩ := by
    apply Zsqrtd.ext <;> simp [APFSib.JointSheets.conjReading, APFSib.JointSheets.pairM]
  rw [h1, GaussianInt.toComplex_def₂ z, GaussianInt.toComplex_def₂ w]
  apply Complex.ext
  · simp [GaussianInt.re_toComplex]
  · simp [GaussianInt.im_toComplex]
    ring

end APFSib.K2OnTwoRings
