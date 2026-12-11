/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_complex_from_phases_a_turn_no_record_sees_on_the_whole_that_a_record_sees_applied_twice_to_one_arm_makes_a_one_block_real_algebra_with_an_adjoint_complex
title: Complex from phases: a turn that no record sees on the whole, and that a record sees applied twice to one arm, makes a one-block real algebra with an adjoint complex
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
restated: 2026-12-04, HEADER ONLY, at the builder's report (MSG_builder_051) that the gate refused the header. The name
 line is set to the file's own name, and lines the header lacked are added. No declaration is changed: every
 line from the end of this comment on is the file as it was (sha256 of the file before: fc68c4f31f2b5a38b24534ef8e529e2373748212465f98af1cdd5abd31f0d44f).
source: CONSULTED FIRST. The author, to Sib, 2026-12-03 07:03 Pacific: "Proceed", on the step put to him at 07:02:
 "type steps 1 to 3 as one theorem for any real algebra with an adjoint, with the two controls". Paper 5
 Supplement v7.33: the Global-phase kernel theorem (1809), "Relative orientation remains represented whenever it
 changes a later recombination record" (1831), and negative control N3, that a discrete nontrivial subgroup of
 the plane's turns is not the full circle (1954). This seat's descent of 06:04 and its named hypothesis of 06:41.
status: For any real algebra with an adjoint, any set of readings and any set of effects that meet the
 hypotheses. Nothing here is a world, and nothing is derived from the inputs. That the turn and the arms are
 elements of the algebra is taken, not derived: it is step 2, and the theorems of 06:41 give it from two
 represented one-arm turns.
statement: in words.
 1. The core. In a real algebra with an adjoint, let an element commute with every element and not be its
    own adjoint. Let the algebra be one block (every self-adjoint element that
    commutes with every element is a real multiple of the unit), let a real multiple of the unit that is an
    adjoint times its element be at least nought, and let no element but nought have its adjoint times itself
    nought. Then the algebra has a central element squaring to minus one.
 2. Step 1. Let the readings tell every two elements apart. If no reading of any effect changes when the turn
    is applied on both sides, the turn commutes with every effect; and if the effects generate the algebra, with
    every element.
 3. Step 3. If some reading changes when an element applied twice is applied on both sides, the element
    applied twice is not the unit. And for a central turn that squares to the unit, the one-arm turn squares to
    the unit.
 4. Together. With readings that tell elements apart, effects that generate, one block, and a turn whose adjoint
    is its inverse: if no reading of an effect sees the turn on the whole, and some reading sees the one-arm
    turn applied twice, the algebra has a central element squaring to minus one.
 5. Controls. In a full real matrix block, and in the quaternions, every central element is its own adjoint;
    so a central turn whose adjoint is its inverse squares to the unit, and its one-arm turn applied twice is
    the unit, which no reading sees. And the complex numbers with i meet every hypothesis of the core, and
    there the adjoint of i is its inverse.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K3sHypothesisUnderTheCutAQuarterTurnOnAFaithfulImageAsOneNamedPropositionAndACentralSquareRootOfMinusOne
import Theorems.Thm_APFSib_the_descent_a_quarter_turn_that_commutes_with_a_faithful_image_and_keeps_it_comes_from_one_central_element_squaring_to_minus_one_which_makes_the_algebra_complex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option autoImplicit false

namespace APFSib.ComplexFromPhases

open APFSib.K3Cut

/-- 1. The core: a central element that is not its own adjoint makes a one-block real algebra complex. -/
theorem a_central_element_that_is_not_its_own_adjoint_gives_a_central_square_root_of_minus_one
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (u : A) (hc : ∀ a : A, u * a = a * u) (hne : star u ≠ u)
    (hblock : ∀ z : A, star z = z → (∀ a : A, z * a = a * z) → ∃ r : ℝ, z = r • (1 : A))
    (hpos : ∀ (x : A) (r : ℝ), star x * x = r • (1 : A) → 0 ≤ r)
    (hproper : ∀ x : A, star x * x = 0 → x = 0) :
    HasCentralSquareRootOfMinusOne A := by
  have hcs : ∀ a : A, star u * a = a * star u := by
    intro a
    have h := congrArg star (hc (star a))
    rw [star_mul, star_mul, star_star] at h
    exact h.symm
  obtain ⟨s, hs⟩ : ∃ s : A, s = u - star u := ⟨_, rfl⟩
  have hs_star : star s = -s := by rw [hs, star_sub, star_star, neg_sub]
  have hs_c : ∀ a : A, s * a = a * s := by
    intro a
    rw [hs, sub_mul, mul_sub, hc a, hcs a]
  have hs_ne : s ≠ 0 := by
    rw [hs]
    intro h
    exact hne (sub_eq_zero.mp h).symm
  obtain ⟨r, hr⟩ := hblock (star s * s) (by rw [star_mul, star_star]) (by
    intro a
    rw [hs_star, neg_mul, neg_mul, mul_neg, mul_assoc, hs_c a, ← mul_assoc, hs_c a, mul_assoc])
  have hr0 : 0 ≤ r := hpos s r hr
  have hrne : r ≠ 0 := by
    intro h
    rw [h, zero_smul] at hr
    exact hs_ne (hproper s hr)
  have hss : s * s = -(r • (1 : A)) := by
    rw [← hr, hs_star, neg_mul, neg_neg]
  have hk : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hr0, inv_mul_cancel₀ hrne]
  refine ⟨(Real.sqrt r)⁻¹ • s, ?_, fun a => ?_⟩
  · rw [smul_mul_smul_comm, hss, smul_neg, smul_smul, hk, one_smul]
  · rw [smul_mul_assoc, mul_smul_comm, hs_c a]

/-- 2. Step 1: a turn that no reading of an effect sees on the whole commutes with every effect. -/
theorem a_turn_that_no_reading_of_an_effect_sees_on_the_whole_commutes_with_every_effect
    {A : Type*} [Ring A] [StarRing A] (Ω : Set (A → ℝ)) (Eff : Set A)
    (hsep : ∀ a b : A, (∀ ω ∈ Ω, ω a = ω b) → a = b)
    (u : A) (hu' : u * star u = 1)
    (h1 : ∀ ω ∈ Ω, ∀ e ∈ Eff, ω (star u * e * u) = ω e) :
    ∀ e ∈ Eff, u * e = e * u := by
  intro e he
  have h : star u * e * u = e := hsep _ _ (fun ω hω => h1 ω hω e he)
  calc u * e = u * (star u * e * u) := by rw [h]
    _ = (u * star u) * e * u := by simp only [mul_assoc]
    _ = e * u := by rw [hu', one_mul]

/-- 2. And where the effects generate the algebra, it commutes with every element. -/
theorem where_the_effects_generate_a_turn_that_no_reading_of_an_effect_sees_on_the_whole_is_central
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (Ω : Set (A → ℝ)) (Eff : Set A)
    (hsep : ∀ a b : A, (∀ ω ∈ Ω, ω a = ω b) → a = b)
    (hgen : Algebra.adjoin ℝ Eff = ⊤)
    (u : A) (hu' : u * star u = 1)
    (h1 : ∀ ω ∈ Ω, ∀ e ∈ Eff, ω (star u * e * u) = ω e) :
    ∀ a : A, u * a = a * u := by
  intro a
  exact APFSib.Descent.what_commutes_with_the_generators_commutes_with_all_they_generate (R := ℝ) Eff u
    (a_turn_that_no_reading_of_an_effect_sees_on_the_whole_commutes_with_every_effect Ω Eff hsep u hu' h1)
    a (by rw [hgen]; exact Algebra.mem_top)

/-- 3. Step 3: if a reading sees an element applied twice, the element applied twice is not the unit. -/
theorem if_a_reading_sees_an_element_applied_twice_then_applied_twice_it_is_not_the_unit
    {A : Type*} [Ring A] [StarRing A] (Ω : Set (A → ℝ)) (x : A)
    (h3 : ∃ ω ∈ Ω, ∃ e : A, ω (star (x * x) * e * (x * x)) ≠ ω e) : x * x ≠ 1 := by
  intro h
  obtain ⟨ω, _, e, hne⟩ := h3
  rw [h, star_one, one_mul, mul_one] at hne
  exact hne rfl

/-- 3. For a central turn that squares to the unit, the one-arm turn squares to the unit. -/
theorem for_a_central_turn_that_squares_to_the_unit_the_one_arm_turn_squares_to_the_unit
    {A : Type*} [Ring A] (u q₁ q₂ : A) (hc : ∀ a : A, u * a = a * u) (hQ : q₁ + q₂ = 1)
    (h11 : q₁ * q₁ = q₁) (h22 : q₂ * q₂ = q₂) (h12 : q₁ * q₂ = 0) (h21 : q₂ * q₁ = 0)
    (huu : u * u = 1) : (u * q₁ + q₂) * (u * q₁ + q₂) = 1 := by
  have e1 : u * q₁ * (u * q₁) = q₁ := by
    rw [mul_assoc, ← mul_assoc q₁, ← hc q₁, mul_assoc, h11, ← mul_assoc, huu, one_mul]
  have e2 : u * q₁ * q₂ = 0 := by rw [mul_assoc, h12, mul_zero]
  have e3 : q₂ * (u * q₁) = 0 := by rw [← mul_assoc, ← hc q₂, mul_assoc, h21, mul_zero]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, h22, add_zero, zero_add, hQ]

/-- 4. Together: no reading of an effect sees the turn on the whole, and some reading sees the one-arm turn
applied twice; then the algebra has a central element squaring to minus one. -/
theorem a_turn_no_reading_sees_on_the_whole_and_some_reading_sees_twice_on_one_arm_makes_the_algebra_complex
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (Ω : Set (A → ℝ)) (Eff : Set A)
    (hsep : ∀ a b : A, (∀ ω ∈ Ω, ω a = ω b) → a = b)
    (hgen : Algebra.adjoin ℝ Eff = ⊤)
    (hblock : ∀ z : A, star z = z → (∀ a : A, z * a = a * z) → ∃ r : ℝ, z = r • (1 : A))
    (hpos : ∀ (x : A) (r : ℝ), star x * x = r • (1 : A) → 0 ≤ r)
    (hproper : ∀ x : A, star x * x = 0 → x = 0)
    (u q₁ q₂ : A) (hu : star u * u = 1) (hu' : u * star u = 1)
    (hQ : q₁ + q₂ = 1) (h11 : q₁ * q₁ = q₁) (h22 : q₂ * q₂ = q₂) (h12 : q₁ * q₂ = 0) (h21 : q₂ * q₁ = 0)
    (h1 : ∀ ω ∈ Ω, ∀ e ∈ Eff, ω (star u * e * u) = ω e)
    (h3 : ∃ ω ∈ Ω, ∃ e : A,
      ω (star ((u * q₁ + q₂) * (u * q₁ + q₂)) * e * ((u * q₁ + q₂) * (u * q₁ + q₂))) ≠ ω e) :
    HasCentralSquareRootOfMinusOne A := by
  have hc : ∀ a : A, u * a = a * u :=
    where_the_effects_generate_a_turn_that_no_reading_of_an_effect_sees_on_the_whole_is_central
      Ω Eff hsep hgen u hu' h1
  have hx : (u * q₁ + q₂) * (u * q₁ + q₂) ≠ 1 :=
    if_a_reading_sees_an_element_applied_twice_then_applied_twice_it_is_not_the_unit Ω _ h3
  have huu : u * u ≠ 1 := fun h =>
    hx (for_a_central_turn_that_squares_to_the_unit_the_one_arm_turn_squares_to_the_unit
      u q₁ q₂ hc hQ h11 h22 h12 h21 h)
  have hne : star u ≠ u := by
    intro h
    rw [h] at hu
    exact huu hu
  exact a_central_element_that_is_not_its_own_adjoint_gives_a_central_square_root_of_minus_one
    u hc hne hblock hpos hproper

/-- 5. Control: in a full real matrix block every central element is its own adjoint. -/
theorem in_a_full_real_matrix_block_every_central_element_is_its_own_adjoint {n : ℕ}
    (u : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ a : Matrix (Fin n) (Fin n) ℝ, u * a = a * u) : star u = u := by
  have hs : u ∈ Set.range (Matrix.scalar (Fin n)) :=
    Matrix.mem_range_scalar_of_commute_single fun i i' _ => (hc (Matrix.single i i' 1)).symm
  obtain ⟨c, rfl⟩ := hs
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- 5. So there a central turn whose adjoint is its inverse has its one-arm turn applied twice the unit. -/
theorem in_a_full_real_matrix_block_the_one_arm_turn_of_a_central_turn_applied_twice_is_the_unit {n : ℕ}
    (u q₁ q₂ : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ a : Matrix (Fin n) (Fin n) ℝ, u * a = a * u)
    (hu : star u * u = 1) (hQ : q₁ + q₂ = 1)
    (h11 : q₁ * q₁ = q₁) (h22 : q₂ * q₂ = q₂) (h12 : q₁ * q₂ = 0) (h21 : q₂ * q₁ = 0) :
    (u * q₁ + q₂) * (u * q₁ + q₂) = 1 := by
  rw [in_a_full_real_matrix_block_every_central_element_is_its_own_adjoint u hc] at hu
  exact for_a_central_turn_that_squares_to_the_unit_the_one_arm_turn_squares_to_the_unit
    u q₁ q₂ hc hQ h11 h22 h12 h21 hu

/-- 5. Control: in the quaternions every central element is its own adjoint. -/
theorem in_the_quaternions_every_central_element_is_its_own_adjoint
    (q : Quaternion ℝ) (hc : ∀ a : Quaternion ℝ, q * a = a * q) : star q = q := by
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
  simp only [mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub] at h1 h2 h3
  have e1 : q.imK = 0 := by linarith
  have e2 : q.imJ = 0 := by linarith
  have e3 : q.imI = 0 := by linarith
  ext <;> simp [e1, e2, e3]

/-- 5. So there a central turn whose adjoint is its inverse squares to the unit. -/
theorem in_the_quaternions_a_central_turn_whose_adjoint_is_its_inverse_squares_to_the_unit
    (q : Quaternion ℝ) (hc : ∀ a : Quaternion ℝ, q * a = a * q) (hu : star q * q = 1) : q * q = 1 := by
  rw [in_the_quaternions_every_central_element_is_its_own_adjoint q hc] at hu
  exact hu

/-- 5. Control: the complex numbers with i meet every hypothesis of the core. -/
theorem the_complex_numbers_with_i_meet_every_hypothesis_of_the_core :
    star Complex.I * Complex.I = 1 ∧ (∀ a : ℂ, Complex.I * a = a * Complex.I) ∧ star Complex.I ≠ Complex.I ∧
      (∀ z : ℂ, star z = z → (∀ a : ℂ, z * a = a * z) → ∃ r : ℝ, z = r • (1 : ℂ)) ∧
      (∀ (x : ℂ) (r : ℝ), star x * x = r • (1 : ℂ) → 0 ≤ r) ∧
      (∀ x : ℂ, star x * x = 0 → x = 0) := by
  refine ⟨by simp, fun a => mul_comm _ _, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Complex.im h
    simp at h'
    linarith
  · intro z hz _
    have him : z.im = 0 := by
      have h' := congrArg Complex.im hz
      simp at h'
      linarith
    refine ⟨z.re, ?_⟩
    apply Complex.ext <;> simp [him]
  · intro x r h
    have h' := congrArg Complex.re h
    simp [Complex.mul_re] at h'
    nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]
  · intro x h
    rcases mul_eq_zero.mp h with h | h
    · exact star_eq_zero.mp h
    · exact h

end APFSib.ComplexFromPhases
