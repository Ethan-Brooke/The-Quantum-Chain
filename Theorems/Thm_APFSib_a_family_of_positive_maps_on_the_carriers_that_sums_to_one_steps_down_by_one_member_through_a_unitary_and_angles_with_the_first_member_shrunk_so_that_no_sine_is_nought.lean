/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_family_of_positive_maps_on_the_carriers_that_sums_to_one_steps_down_by_one_member_through_a_unitary_and_angles_with_the_first_member_shrunk_so_that_no_sine_is_nought
title: A family of positive maps on the carriers that sums to one steps down by one member, through a unitary
 and angles, with the first member shrunk so that no sine is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 14:42 Pacific: "ok, back to work", to this seat's line of 14:39, whose second
 part is: "type the spectral step and the step down from k + 1 members to k." This seat's row
 218's file (herm_diag: a hermitian map on the carriers' corners is Qᴴ Λ Q with Q unitary and Λ real diagonal,
 from Mathlib's spectral theorem). Mathlib's positive semidefinite matrices (Mathlib.LinearAlgebra.Matrix.PosDef:
 add, smul, zero, posSemidef_sum, mul_mul_conjTranspose_same, diag_nonneg, isHermitian), the order on the complex
 numbers (Complex.zero_le_real) and the inverse cosine (Real.cos_arccos, Real.sin_arccos). This seat's row 263,
 for the form the stage takes its unitary, its angles and its follow-on's maps in.
status: PROVED. Of matrices and real numbers alone. It asks nothing of any world, and it names no instrument.
statement: in words. "Positive" is Mathlib's positive semidefinite. D_0 is the diagonal of cos θ and D_1 the
 diagonal of sin θ, on the carriers' corners.
 1. (angle_of_a_share) A real number from nought up to, but not at, one is the square of the cosine of an angle
    whose sine is above nought; the square of that sine is one less the number.
 2. (diag_entries_nonneg, diag_entries_le_one) Let X be Qᴴ Λ Q with Q Qᴴ one and Λ real diagonal. If X is
    positive, every entry of Λ is at least nought. If one less X is positive, every entry of Λ is at most one.
 3. (rdiag_mul, rdiag_ct) Two real diagonals multiply entry by entry; a real diagonal is its own adjoint.
 4. (a_family_of_positive_maps_that_sums_to_one_steps_down_by_one_member) Let E be a family of m + 2 positive
    maps on the carriers that sums to one, and δ a real number above nought and at most one. Then there are a
    unitary Y on the carriers, an angle θ at each corner, and a family F of m + 1 positive maps that sums to
    one, such that Yᴴ D_0 D_0 Y is (1 − δ) times E 0; Yᴴ D_1 (F 0) D_1 Y is E 1 plus δ times E 0; and for
    every later o, Yᴴ D_1 (F o) D_1 Y is E (o + 1).
note: 4 is the step the induction on the number of answers takes: row 263's stage with this Y and θ, and with
 a follow-on near the family F, is near the family E but for δ times E 0 at its first two members. The first
 member is shrunk by (1 − δ) so that sin θ is nowhere nought and D_1 has an inverse; without that the step
 would need the kernel of D_1 treated apart. F o is (D_1⁻¹ Y) E' o (D_1⁻¹ Y)ᴴ, with E' the members passed
 down. Not said: the induction; any tree or instrument; the bridge from the target's Pos on Fin 4 to Mathlib's
 positive semidefinite on the carriers' corners; the measurement clause (item 7 of way 1); the assembly (item
 8). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Theorems.Thm_APFSib_given_trees_near_each_gate_and_yes_no_trees_near_every_positive_contraction_on_one_number_every_positive_contraction_on_rank_four_is_near_an_effect_of_the_joint_read_and_held

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace APFSib.StepDownThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Reals

/-- A share from nought up to, but not at, one is the square of a cosine whose sine is above nought. -/
theorem angle_of_a_share (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∃ θ : ℝ, Real.cos θ ^ 2 = x ∧ Real.sin θ ^ 2 = 1 - x ∧ 0 < Real.sin θ := by
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr h1.le
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hc : Real.cos (Real.arccos √x) = √x := Real.cos_arccos (by linarith) hs1
  have hsn : Real.sin (Real.arccos √x) = √(1 - x) := by
    rw [Real.sin_arccos, Real.sq_sqrt h0]
  refine ⟨Real.arccos √x, ?_, ?_, ?_⟩
  · rw [hc, Real.sq_sqrt h0]
  · rw [hsn, Real.sq_sqrt (by linarith)]
  · rw [hsn]
    exact Real.sqrt_pos.mpr (by linarith)

end Reals

section Matrices

/-- A positive map that is Qᴴ Λ Q, with Q Qᴴ one and Λ real diagonal, has every entry of Λ at least nought. -/
theorem diag_entries_nonneg (X Q : M4) (lam : Fin 2 × Fin 2 → ℝ) (hX : X.PosSemidef) (hQ2 : Q * Qᴴ = 1)
    (hXQ : X = Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q) (p : Fin 2 × Fin 2) : 0 ≤ lam p := by
  have hD : Q * X * Qᴴ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by
    rw [hXQ]
    calc Q * (Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q) * Qᴴ
        = (Q * Qᴴ) * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * (Q * Qᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
  have h := (hX.mul_mul_conjTranspose_same Q).diag_nonneg (i := p)
  rw [hD, Matrix.diagonal_apply_eq] at h
  exact Complex.zero_le_real.mp h

/-- The same where one less the map is positive: every entry of Λ is at most one. -/
theorem diag_entries_le_one (X Q : M4) (lam : Fin 2 × Fin 2 → ℝ) (hX : (1 - X).PosSemidef) (hQ2 : Q * Qᴴ = 1)
    (hXQ : X = Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q) (p : Fin 2 × Fin 2) : lam p ≤ 1 := by
  have hD : Q * X * Qᴴ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by
    rw [hXQ]
    calc Q * (Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q) * Qᴴ
        = (Q * Qᴴ) * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * (Q * Qᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
  have h := (hX.mul_mul_conjTranspose_same Q).diag_nonneg (i := p)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ2, hD, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.diagonal_apply_eq] at h
  have h' : (0 : ℂ) ≤ ((1 - lam p : ℝ) : ℂ) := by
    push_cast
    exact h
  have h'' := Complex.zero_le_real.mp h'
  linarith

/-- Two real diagonals whose entries multiply to `g` have product the diagonal of `g`. -/
theorem rdiag_mul (f f' g : Fin 2 × Fin 2 → ℝ) (h : ∀ p, f p * f' p = g p) :
    (Matrix.diagonal fun p => ((f p : ℝ) : ℂ)) * (Matrix.diagonal fun p => ((f' p : ℝ) : ℂ)) =
      Matrix.diagonal fun p => ((g p : ℝ) : ℂ) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  rw [← Complex.ofReal_mul, h p]

/-- A real diagonal is its own adjoint. -/
theorem rdiag_ct (f : Fin 2 × Fin 2 → ℝ) :
    (Matrix.diagonal fun p => ((f p : ℝ) : ℂ))ᴴ = Matrix.diagonal fun p => ((f p : ℝ) : ℂ) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp

end Matrices

section StepDown

/-- **A family of positive maps on the carriers that sums to one steps down by one member.** -/
theorem a_family_of_positive_maps_that_sums_to_one_steps_down_by_one_member {m : ℕ} (E : Fin (m + 2) → M4)
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (Y : M4) (θ : Fin 2 × Fin 2 → ℝ) (F : Fin (m + 1) → M4),
      Yᴴ * Y = 1 ∧ (∀ o, (F o).PosSemidef) ∧ ∑ o, F o = 1 ∧
      Yᴴ * ((Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ)) *
        (Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ))) * Y = ((1 - δ : ℝ) : ℂ) • E 0 ∧
      ∀ o : Fin (m + 1), Yᴴ * ((Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) * F o *
        (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ))) * Y =
          E (Fin.succ o) + (if o = 0 then ((δ : ℝ) : ℂ) • E 0 else 0) := by
  obtain ⟨Q, lam, hQ1, hQ2, hEQ⟩ := APFSib.JointEffThm.herm_diag (E 0) (hE 0).isHermitian
  -- the rest of the family
  have hrest : ∑ i : Fin (m + 1), E (Fin.succ i) = 1 - E 0 := by
    have h := Fin.sum_univ_succ E
    rw [← hsum, h, add_sub_cancel_left]
  have hrestpos : (1 - E 0).PosSemidef := by
    rw [← hrest]
    exact Matrix.posSemidef_sum _ (fun i _ => hE _)
  have hlam0 := diag_entries_nonneg (E 0) Q lam (hE 0) hQ2 hEQ
  have hlam1 := diag_entries_le_one (E 0) Q lam hrestpos hQ2 hEQ
  -- the angles
  have hx0 : ∀ p, 0 ≤ (1 - δ) * lam p := fun p => mul_nonneg (by linarith) (hlam0 p)
  have hx1 : ∀ p, (1 - δ) * lam p < 1 := fun p => by
    have := mul_le_mul_of_nonneg_left (hlam1 p) (by linarith : (0 : ℝ) ≤ 1 - δ)
    linarith
  choose θ hc hs hspos using fun p => angle_of_a_share ((1 - δ) * lam p) (hx0 p) (hx1 p)
  -- the diagonals
  have hDsDi : (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) *
      (Matrix.diagonal fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [rdiag_mul _ _ (fun _ => 1) (fun p => mul_inv_cancel₀ (hspos p).ne'), ← Matrix.diagonal_one]
    simp only [Complex.ofReal_one]
  have hDiDs : (Matrix.diagonal fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) *
      (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) = 1 := by
    rw [rdiag_mul _ _ (fun _ => 1) (fun p => inv_mul_cancel₀ (hspos p).ne'), ← Matrix.diagonal_one]
    simp only [Complex.ofReal_one]
  have hLam : Q * E 0 * Qᴴ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by
    rw [hEQ]
    calc Q * (Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q) * Qᴴ
        = (Q * Qᴴ) * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * (Q * Qᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
  have hDcDc : (Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ)) *
      (Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ)) =
      ((1 - δ : ℝ) : ℂ) • Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by
    rw [rdiag_mul _ _ (fun p => (1 - δ) * lam p) (fun p => by rw [← hc p, sq])]
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    · simp only [Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul, mul_zero]
  have hDsDs : (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) *
      (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) =
      1 - ((1 - δ : ℝ) : ℂ) • Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by
    rw [rdiag_mul _ _ (fun p => 1 - (1 - δ) * lam p) (fun p => by rw [← hs p, sq])]
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
    · simp only [Matrix.diagonal_apply_ne _ h, Matrix.sub_apply, Matrix.one_apply_ne h, Matrix.smul_apply,
        smul_eq_mul, mul_zero, sub_zero]
  -- the members to pass down
  obtain ⟨E', hE'⟩ : ∃ E' : Fin (m + 1) → M4,
      ∀ o, E' o = E (Fin.succ o) + (if o = 0 then ((δ : ℝ) : ℂ) • E 0 else 0) := ⟨_, fun _ => rfl⟩
  have hE'pos : ∀ o, (E' o).PosSemidef := fun o => by
    rw [hE' o]
    refine (hE _).add ?_
    by_cases ho : o = 0
    · rw [if_pos ho]
      exact (hE 0).smul (Complex.zero_le_real.mpr hδ0.le)
    · rw [if_neg ho]
      exact Matrix.PosSemidef.zero
  have hE'sum : ∑ o, E' o = 1 - ((1 - δ : ℝ) : ℂ) • E 0 := by
    have h1 : ∑ o : Fin (m + 1), (if o = 0 then ((δ : ℝ) : ℂ) • E 0 else 0) = ((δ : ℝ) : ℂ) • E 0 := by
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (m + 1)) (fun _ => ((δ : ℝ) : ℂ) • E 0),
        if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (fun o _ => hE' o), Finset.sum_add_distrib, hrest, h1, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul, sub_add_eq_add_sub, sub_sub_eq_add_sub]
  refine ⟨Q, θ, fun o => (Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) * Q) * E' o *
    (Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) * Q)ᴴ, hQ1,
    fun o => (hE'pos o).mul_mul_conjTranspose_same _, ?_, ?_, fun o => ?_⟩
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hE'sum, Matrix.conjTranspose_mul, rdiag_ct]
    calc (Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) * Q) * (1 - ((1 - δ : ℝ) : ℂ) • E 0) *
          (Qᴴ * Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)))
        = Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) *
            (Q * Qᴴ - ((1 - δ : ℝ) : ℂ) • (Q * E 0 * Qᴴ)) *
            Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) *
            ((Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) *
              (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ))) *
            Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) := by rw [hQ2, hLam, hDsDs]
      _ = (Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) *
            (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ))) *
            ((Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) *
              Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDiDs, hDsDi, Matrix.one_mul]
  · rw [hDcDc, Matrix.mul_smul, Matrix.smul_mul, ← hEQ]
  · rw [← hE' o, Matrix.conjTranspose_mul, rdiag_ct]
    calc Qᴴ * ((Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) *
          ((Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) * Q) * E' o *
            (Qᴴ * Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)))) *
          (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ))) * Q
        = (Qᴴ * (((Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) *
            Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ))) * Q)) * E' o *
          ((Qᴴ * (Matrix.diagonal (fun c => (((Real.sin (θ c))⁻¹ : ℝ) : ℂ)) *
            (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)))) * Q) := by
          simp only [Matrix.mul_assoc]
      _ = E' o := by
          rw [hDsDi, hDiDs, Matrix.one_mul, Matrix.mul_one, hQ1, Matrix.one_mul, Matrix.mul_one]

end StepDown

end APFSib.StepDownThm
