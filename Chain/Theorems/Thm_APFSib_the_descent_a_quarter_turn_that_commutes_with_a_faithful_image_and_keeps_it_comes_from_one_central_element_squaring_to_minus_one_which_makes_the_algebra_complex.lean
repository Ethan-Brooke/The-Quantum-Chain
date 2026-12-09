/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_descent_a_quarter_turn_that_commutes_with_a_faithful_image_and_keeps_it_comes_from_one_central_element_squaring_to_minus_one_which_makes_the_algebra_complex
title: The descent: a quarter-turn that commutes with a faithful image and keeps it comes from one central element squaring to minus one, which makes the algebra complex
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-03 05:53 Pacific, "Proceed", to this seat's line: "the descent (piece 7 on the map,
 short algebra), and read K3 the way I read K2." A direction and no ruling. Paper 5 Supplement v7.33, read and
 not edited. Lines 2001 to 2025, "Held-to-observable descent criterion": for a faithful unital representation
 of the real closed-readout algebra on the Held carrier, if the transported quarter-turn commutes with the
 whole image and the image is closed under it (the J-module closure), then the quarter-turn "belongs to the
 represented readout algebra. Its unique preimage" is central and squares to minus one. Lines 1856 to 1881:
 commutation "on the typed generating morphisms" extends to the algebra they generate, and "A central
 square-minus-one element therefore selects the complex blocks".
status: PROVED as stated. For any rings. Nothing here is a world. Nothing is derived from the inputs.
statement: in words.
 1. (The descent.) For ANY two rings and any one-to-one ring map between them: if an element J of the
    second squares to minus one, commutes with every image, and J times any image is again an image, then
    there is exactly one element of the first that maps to J. It is central and squares to minus one.
 2. (The mathematical half of generator completeness.) In any algebra, an element that commutes with every
    member of a set commutes with everything the set generates.
 3. (The algebra becomes complex.) In any real algebra, a central element that squares to minus one gives
    a map of the complex numbers into the algebra, sending i to that element, whose every value is central.
 4. (Negative control, real blocks.) In the full algebra of real square matrices of any rank above nought,
    no central element squares to minus one.
 5. (Negative control, the quaternions.) No central quaternion squares to minus one.
 6. (The complex block has one.) In the complex square matrices, i times the unit is central and squares
    to minus one.
 What is not here. That the quarter-turn exists, that it commutes with the typed generators, and that the
 image is closed under it: those are clauses 13 to 23 and are hypotheses here. That the typed generators
 generate the completed algebra (clause 21's premise): 2 says only what follows if they do. The
 classification of finite real C*-algebras into real, complex and quaternionic blocks, which the Supplement
 imports: 4 to 6 are the three cases on single blocks (for the quaternions, rank one only), not the
 classification. Common-phase record-nullity (clause 24) is not used.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Quaternion

set_option autoImplicit false

namespace APFSib.Descent

/-- 1. The descent. -/
theorem the_quarter_turn_descends_to_exactly_one_central_element_that_squares_to_minus_one
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (hπ : Function.Injective π)
    (J : B) (hJ : J * J = -1)
    (hcomm : ∀ a : A, J * π a = π a * J)
    (hclos : ∀ a : A, ∃ a' : A, π a' = J * π a) :
    ∃ j : A, π j = J ∧ (∀ a : A, j * a = a * j) ∧ j * j = -1 ∧ ∀ j' : A, π j' = J → j' = j := by
  obtain ⟨j, hj⟩ := hclos 1
  rw [map_one, mul_one] at hj
  refine ⟨j, hj, fun a => hπ ?_, hπ ?_, fun j' hj' => hπ (hj'.trans hj.symm)⟩
  · rw [map_mul, map_mul, hj]
    exact hcomm a
  · rw [map_mul, hj, hJ, map_neg, map_one]

/-- 2. What commutes with the generators commutes with all they generate. -/
theorem what_commutes_with_the_generators_commutes_with_all_they_generate
    {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (G : Set B) (J : B)
    (h : ∀ g ∈ G, J * g = g * J) :
    ∀ x ∈ Algebra.adjoin R G, J * x = x * J := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap r => exact (Algebra.commutes r J).symm
  | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

/-- 3. A central element that squares to minus one makes a real algebra complex. -/
theorem a_central_element_that_squares_to_minus_one_makes_a_real_algebra_complex
    {A : Type*} [Ring A] [Algebra ℝ A] (j : A) (hj : j * j = -1) (hc : ∀ a : A, j * a = a * j) :
    ∃ φ : ℂ →ₐ[ℝ] A, φ Complex.I = j ∧ (∀ z : ℂ, φ z = algebraMap ℝ A z.re + z.im • j) ∧
      ∀ (z : ℂ) (a : A), φ z * a = a * φ z := by
  refine ⟨Complex.liftAux j hj, Complex.liftAux_apply_I j hj, fun z => rfl, fun z a => ?_⟩
  rw [Complex.liftAux_apply, add_mul, mul_add, Algebra.commutes, smul_mul_assoc, mul_smul_comm, hc a]

/-- 4. No central element of a full real matrix block squares to minus one. -/
theorem no_central_element_of_a_full_real_matrix_block_squares_to_minus_one {n : ℕ} (hn : 0 < n) :
    ¬ ∃ j : Matrix (Fin n) (Fin n) ℝ, (∀ a : Matrix (Fin n) (Fin n) ℝ, j * a = a * j) ∧ j * j = -1 := by
  rintro ⟨j, hc, hj⟩
  have hs : j ∈ Set.range (Matrix.scalar (Fin n)) :=
    Matrix.mem_range_scalar_of_commute_single fun i i' _ => (hc (Matrix.single i i' 1)).symm
  obtain ⟨r, rfl⟩ := hs
  have h0 := congrFun (congrFun hj ⟨0, hn⟩) ⟨0, hn⟩
  simp at h0
  nlinarith [mul_self_nonneg r]

/-- 5. No central quaternion squares to minus one. -/
theorem no_central_quaternion_squares_to_minus_one :
    ¬ ∃ q : Quaternion ℝ, (∀ a : Quaternion ℝ, q * a = a * q) ∧ q * q = -1 := by
  rintro ⟨q, hc, hq⟩
  have kJ : ∀ a : Quaternion ℝ,
      q.re * a.imJ - q.imI * a.imK + q.imJ * a.re + q.imK * a.imI =
        a.re * q.imJ - a.imI * q.imK + a.imJ * q.re + a.imK * q.imI := by
    intro a
    have h := congrArg (fun x : Quaternion ℝ => x.imJ) (hc a)
    simpa only [Quaternion.imJ_mul] using h
  have kK : ∀ a : Quaternion ℝ,
      q.re * a.imK + q.imI * a.imJ - q.imJ * a.imI + q.imK * a.re =
        a.re * q.imK + a.imI * q.imJ - a.imJ * q.imI + a.imK * q.re := by
    intro a
    have h := congrArg (fun x : Quaternion ℝ => x.imK) (hc a)
    simpa only [Quaternion.imK_mul] using h
  have h1 := kJ ⟨0, 1, 0, 0⟩
  have h2 := kK ⟨0, 1, 0, 0⟩
  have h3 := kK ⟨0, 0, 1, 0⟩
  have h4 := congrArg (fun x : Quaternion ℝ => x.re) hq
  simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one] at h4
  simp only [mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub] at h1 h2 h3
  have e1 : q.imK = 0 := by linarith
  have e2 : q.imJ = 0 := by linarith
  have e3 : q.imI = 0 := by linarith
  rw [e1, e2, e3] at h4
  nlinarith [mul_self_nonneg q.re]

/-- 6. In the complex matrices, i times the unit is central and squares to minus one. -/
theorem in_the_complex_matrices_i_times_the_unit_is_central_and_squares_to_minus_one (n : ℕ) :
    (∀ a : Matrix (Fin n) (Fin n) ℂ,
        (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * a = a * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) ∧
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = -1 := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · rw [smul_mul_smul_comm, mul_one, Complex.I_mul_I, neg_one_smul]

end APFSib.Descent
