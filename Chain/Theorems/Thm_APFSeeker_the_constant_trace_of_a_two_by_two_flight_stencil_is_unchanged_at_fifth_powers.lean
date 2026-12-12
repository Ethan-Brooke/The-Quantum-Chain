/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_constant_trace_of_a_two_by_two_flight_stencil_is_unchanged_at_fifth_powers
title: Fifth powers preserve the constant trace of the two-column flight stencil
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: Frobenius fixes the constant coefficient in this Laurent algebra. The two-by-two trace calculation then fixes the home coefficient at every fifth-power iteration.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheNativeReflectionAndFiniteFieldSymbolOfTheOriginalFlight
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace Seeker.FlightSymbol

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : CharP Laurent 5 := by
  apply charP_of_injective_algebraMap (R := K) (A := Laurent) _ 5
  intro a b eq
  have coefficient := congrArg (fun p : Laurent => p.coeff 0) eq
  change Finsupp.single (0:Place) a 0 = Finsupp.single (0:Place) b 0 at coefficient
  simpa using coefficient

/-- A Laurent monomial contributes to the constant coefficient after a fifth power exactly
when it was already at the origin. Its coefficient in the prime field is fixed. -/
theorem constantFifth (P : Laurent) : (P^5).coeff 0 = P.coeff 0 := by
  induction P using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add q c p _ _ inherited =>
    rw [add_pow_char]
    have fixed : c^5=c := by revert c; decide
    have origin : 5 • q = 0 ↔ q=0 := by obtain ⟨i,j,k⟩:=q; simp [Prod.ext_iff]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,inherited,origin,fixed]

/-- The matrix trace obeys Frobenius without requiring the matrix coefficients to be diagonal. -/
theorem fifthTrace (M : Transfer) : Matrix.trace (M^5) = (Matrix.trace M)^5 := by
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  have polynomial : Matrix.trace (M^5) - (Matrix.trace M)^5 =
      5*((a+d)*(b*c-a*d)*((a+d)^2+(b*c-a*d))) := by
    simp [a,b,c,d,Matrix.trace,Matrix.diag,Fin.sum_univ_two,pow_succ,Matrix.mul_apply]
    ring
  have char : (5:Laurent)=0 := CharP.cast_eq_zero Laurent 5
  simpa only [char,zero_mul,sub_eq_zero] using polynomial

/-- The constant trace at any iterated fifth power equals the original constant trace. -/
theorem primeTrace (M : Transfer) (k : ℕ) :
    (Matrix.trace (M^(5^k))).coeff 0 = (Matrix.trace M).coeff 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_mul,fifthTrace,constantFifth,ih]

end Seeker.FlightSymbol
end
