/-
APFSib.TraceDuality. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 22:27 Pacific, "proceed", to this seat's line "type that statement, with the 32
clauses as hypotheses on a fragment and the far end as the conclusion, and read it against the Supplement.
Then try the proof and report the clause where it stops."

One name, for the last step of Paper 5's soundness theorem (Supplement v7.33, "Physical-state density
extension": "Finite trace duality then gives the density operator").

dualOf: the matrix of a linear functional on the matrices of rank n, read off its values on the matrix units.

A definition. Nothing here is a world, and nothing is derived from the inputs.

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
