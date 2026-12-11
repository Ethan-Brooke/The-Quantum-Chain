/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_middle_relay_coefficient_is_a_central_binomial_number_or_zero
title: The middle coefficient of the relay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation, Seeker 117 and the original Paper 6 relay.
status: On the supplied original world.
statement: The middle coefficient in even degree is zero or an explicit central binomial coefficient.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheMiddleCoefficientOfTheRelay
import Definitions.Def_APFSeeker_TheHomogeneousPowerOfATwoByTwoTransfer
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Complex.Basic

set_option autoImplicit false
noncomputable section
open Polynomial
namespace Seeker.Middle118

private theorem form (r : ℕ) :
    center r = (-Complex.I)^r * (expand ℂ 2 ((X+C (-1 : ℂ))^r)).coeff r := by
  have h₁ : Sym118.lin relay 0 = 1 + X := by simp [Sym118.lin,relay]
  have h₂ : Sym118.lin relay 1 = C Complex.I + C (-Complex.I) * X := rfl
  have h₃ : (1 + X) * (C Complex.I + C (-Complex.I) * X) =
      C (-Complex.I) * (X^2 + C (-1 : ℂ)) := by simp only [map_neg, map_one]; ring
  change ((Sym118.lin relay 0)^(2*r-r) * (Sym118.lin relay 1)^r).coeff r = _
  rw [show 2*r-r=r by omega, h₁,h₂,← mul_pow,h₃,mul_pow,← map_pow,coeff_C_mul]
  simp

theorem evenCenter (m : ℕ) : center (2*m) = (Nat.choose (2*m) m : ℂ) := by
  rw [form,coeff_expand_mul' (by decide : 0 < 2),coeff_X_add_C_pow]
  rw [show 2*m-m=m by omega, pow_mul]
  have h : (-Complex.I)^2 = -1 := by simp [sq]
  rw [h,← mul_assoc,← mul_pow]
  simp

theorem oddCenter (m : ℕ) : center (2*m+1) = 0 := by
  rw [form,coeff_expand (by decide : 0 < 2),if_neg (by omega : ¬ 2 ∣ 2*m+1),mul_zero]

end Seeker.Middle118
end
