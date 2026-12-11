/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_axis_shifts_select_the_middle_entry_in_each_symmetric_power
title: Three independent axis shifts select the middle coefficient
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation, Seeker 117 and the original Paper 6 relay.
status: On the supplied original world.
statement: At even degree each home coefficient in the homogeneous trace comes from the middle index on all three axes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheThreeAxisWeightsOfTheOriginalFlight
import Theorems.Thm_APFSeeker_the_middle_relay_coefficient_is_a_central_binomial_number_or_zero
import Theorems.Thm_APFSeeker_the_exact_flight_matrix_reads_the_native_home_gain

set_option autoImplicit false
noncomputable section
open Polynomial
open Seeker.FlightSymbol (axis Place)
open Seeker.Grid118 (R Mat tick lap)
open Seeker.Sym118 (mat poly lin mat_mul)
open Seeker.Middle118 (relay mid center)
namespace Seeker.Axis118

private theorem splitTick (k : Fin 3) : tick k = diag k * relay.map scalar := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tick,diag,Matrix.diagonal_mul,relay,scalar]

private theorem mapEntry (n : ℕ) (i j : Fin (n+1)) :
    mat n (relay.map scalar) i j = scalar (mat n relay i j) := by
  change _ = scalar ((poly n relay j).coeff i.val)
  rw [← Polynomial.coeff_map]
  simp [mat,poly,lin,Polynomial.map_mul,Polynomial.map_pow]

private theorem diagEntry (n : ℕ) (k : Fin 3) (i j : Fin (n+1)) :
    mat n (diag k) i j = if i=j then AddMonoidAlgebra.single (shift n j k) 1 else 0 := by
  have h₀ : lin (diag k) 0 = C (AddMonoidAlgebra.single (axis k) (1 : ℂ)) := by
    simp [lin,diag]
  have h₁ : lin (diag k) 1 = C (AddMonoidAlgebra.single (-axis k) (1 : ℂ)) * X := by
    simp [lin,diag]
  rw [mat,poly,h₀,h₁,mul_pow,← mul_assoc,← map_pow,← map_pow,← map_mul,
    coeff_C_mul_X_pow]
  simp [shift, Fin.ext_iff]

private theorem entry (n : ℕ) (k : Fin 3) (i j : Fin (n+1)) :
    mat n (tick k) i j = AddMonoidAlgebra.single (shift n i k) (mat n relay i j) := by
  rw [splitTick, mat_mul, Matrix.mul_apply]
  simp_rw [diagEntry, mapEntry]
  rw [Finset.sum_eq_single i]
  · simp [scalar]
  · intro h _ ne
    simp [Ne.symm ne]
  · simp

private theorem balancing (r : ℕ) (i j h : Fin (2*r+1)) :
    shift (2*r) i 0 + (shift (2*r) j 2 + shift (2*r) h 1) = 0 ↔
      i = mid r ∧ j = mid r ∧ h = mid r := by
  have ai := i.isLt; have aj := j.isLt; have ah := h.isLt
  simp [shift, axis, Prod.ext_iff, Fin.ext_iff, mid, Prod.smul_mk]
  omega

private theorem ctSum {ι : Type*} [Fintype ι] (f : ι → R) :
    (∑ i, f i).coeff 0 = ∑ i, (f i).coeff 0 := by
  simp

theorem middleTrace (r : ℕ) :
    (Matrix.trace (mat (2*r) lap)).coeff 0 = center r ^ 3 := by
  let k := mid r
  have term (i j h : Fin (2*r+1)) :
      (mat (2*r) (tick 0) i j * (mat (2*r) (tick 2) j h * mat (2*r) (tick 1) h i)).coeff 0 =
      if i=k ∧ j=k ∧ h=k then center r ^ 3 else 0 := by
    simp only [entry,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases e : i=k ∧ j=k ∧ h=k
    · rw [if_pos ((balancing r i j h).mpr e), if_pos e]
      obtain ⟨rfl,rfl,rfl⟩ := e
      simp [k,center,pow_succ,mul_assoc]
    · rw [if_neg (fun q => e ((balancing r i j h).mp q)), if_neg e]
  rw [lap,mat_mul,mat_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum,ctSum,term]
  classical
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

end Seeker.Axis118
end
