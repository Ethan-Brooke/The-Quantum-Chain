/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheDiagonalCoefficientsOfTheHomogeneousTransfer
title: The diagonal coefficients of the homogeneous transfer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation and the original Paper 6 relay.
status: Matrix identity over a commutative ring.
statement: Natural-number indexing expresses the trace of each finite homogeneous transfer as a sum of its diagonal coefficients.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheHomogeneousPowerOfATwoByTwoTransfer

set_option autoImplicit false

noncomputable section
namespace Seeker.Character118

open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
local notation "M₂" => Matrix (Fin 2) (Fin 2) R

/-- The univariate column at a natural number index. -/
def column (A : M₂) (n j : ℕ) : R[X] :=
  (Sym118.lin A 0) ^ (n-j) * (Sym118.lin A 1)^j

/-- The diagonal coefficient of the natural-index column. -/
def entry (A : M₂) (n j : ℕ) : R := (column A n j).coeff j

/-- The sum of the diagonal coefficients from zero through the degree. -/
def tally (A : M₂) (n : ℕ) : R := ∑ j ∈ Finset.range (n+1), entry A n j

end Seeker.Character118
end
