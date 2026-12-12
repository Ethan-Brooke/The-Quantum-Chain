/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheHomogeneousPowerOfATwoByTwoTransfer
title: Homogeneous powers of the two-component transfer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation and the native Paper 6 relay.
status: Ordinary algebra of finite matrices over a commutative ring.
statement: Substitution on homogeneous polynomials sends a product of matrices to the product of their coefficient matrices.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Seeker.Sym118

open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]
noncomputable section

/-- The univariate linear polynomial obtained from one column. -/
def lin (A : Matrix (Fin 2) (Fin 2) R) (c : Fin 2) : R[X] :=
  C (A 0 c) + C (A 1 c) * X

/-- The image of the j-th degree-n monomial, with the first variable set to one. -/
def poly (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (j : Fin (n+1)) : R[X] :=
  lin A 0 ^ (n - j.val) * lin A 1 ^ j.val

/-- The matrix of homogeneous substitution in the ordered monomial basis. -/
def mat (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j ↦ (poly n A j).coeff i.val

private def homogeneousLin (A : Matrix (Fin 2) (Fin 2) R) (c : Fin 2) : MvPolynomial (Fin 2) R :=
  MvPolynomial.C (A 0 c) * MvPolynomial.X 1 + MvPolynomial.C (A 1 c) * MvPolynomial.X 0

private theorem homogeneousLin_degree (A : Matrix (Fin 2) (Fin 2) R) (c : Fin 2) :
    (homogeneousLin A c).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)

private theorem homogeneousColumn (n : ℕ) (B : Matrix (Fin 2) (Fin 2) R) (j : Fin (n+1)) :
    (poly n B j).homogenize n =
      homogeneousLin B 0 ^ (n-j.val) * homogeneousLin B 1 ^ j.val := by
  apply Polynomial.homogenize_eq_of_isHomogeneous
  · have h := ((homogeneousLin_degree B 0).pow (n-j.val)).mul
        ((homogeneousLin_degree B 1).pow j.val)
    simpa only [one_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] using h
  · simp [poly, lin, homogeneousLin, Polynomial.C_eq_algebraMap]

private theorem columnProduct (A B : Matrix (Fin 2) (Fin 2) R) (c : Fin 2) :
    MvPolynomial.aeval ![lin A 1, lin A 0] (homogeneousLin B c) = lin (A*B) c := by
  simp [homogeneousLin, lin, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem evaluateForm (p : R[X]) (n : ℕ) (u v : R[X]) :
    MvPolynomial.aeval ![v,u] (p.homogenize n) =
      ∑ k : Fin (n+1), C (p.coeff k.val) * (u^(n-k.val) * v^k.val) := by
  classical
  simp [Polynomial.homogenize, MvPolynomial.aeval_monomial, Finsupp.prod_fintype,
    Fin.prod_univ_two, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_comm]
  exact Finset.sum_range _

/-- Taking the homogeneous coefficient matrix respects composition of the two linear maps. -/
theorem mat_mul (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) R) :
    mat n (A * B) = mat n A * mat n B := by
  classical
  ext i j
  have he := evaluateForm (poly n B j) n (lin A 0) (lin A 1)
  rw [homogeneousColumn, map_mul, map_pow, map_pow, columnProduct, columnProduct] at he
  change (poly n (A*B) j).coeff _ = _
  rw [poly, he, Polynomial.finsetSum_coeff, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coeff_C_mul, mat, poly]
  exact mul_comm _ _

end
end Seeker.Sym118

