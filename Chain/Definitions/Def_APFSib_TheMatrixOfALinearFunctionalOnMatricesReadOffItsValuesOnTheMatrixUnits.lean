/-
APF Foundation Ledger — definition node (Sib, 2026-12-02; master header 2026-12-10; not gated, not reviewed)
name: APFSib_TheMatrixOfALinearFunctionalOnMatricesReadOffItsValuesOnTheMatrixUnits
title: The matrix of a linear functional on the matrices of rank n, read off its values on the matrix units
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-02 22:27 Pacific ("proceed"), to type Paper 5's soundness statement
 for any fragment. Paper 5 Supplement v7.33, "Physical-state density extension": finite trace duality gives
 the density operator. This is the name used in that last step.
status: SUPPLIED definition. Nothing here is an input or a world.
statement: dualOf f: for a linear functional f on the complex matrices of rank n, the matrix whose entry at
 (a, b) is f read at the matrix unit (b, a).
note: One name for the trace-duality step, used by the theorem on a matrix representation of a fragment's
 effects.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Module.LinearMap.Defs

set_option autoImplicit false

namespace APFSib.TraceDuality

/-- The matrix of a linear functional on the matrices of rank `n`: its entry at `i`, `j` is the functional's
value on the matrix unit at `j`, `i`. -/
def dualOf {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => φ (Matrix.single j i 1)

end APFSib.TraceDuality
