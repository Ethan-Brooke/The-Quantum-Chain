/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_ACoinAsAComplexMatrixRoundsAtRestSettlingToALimitThatLosesNothingAndATickOfTheGridThatLosesNothing
title: A coin as a complex matrix, rounds at rest settling to a limit that loses nothing, and a tick of the grid that
 loses nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:32 Pacific: "Keep pushing on the loose threads here", after Sib 519.
status: DEFINITIONS; research, record 196.
statement: (1) gc: a Gaussian integer as a complex number. (2) toCM: a coin as a two-by-two complex matrix.
 (3) SettlesAtRest: with one common nonzero factor per round taken off, the powers of the coin's cube (its round on
 a still field, Sib 519) settle to a limit that loses nothing (a matrix whose determinant is a unit). This is what a
 continuum limit says at no momentum: row 1650 at k = 0, with the eighth turn as the factor and one as the limit.
 (4) TickLosesNothing: no tick of the coin along any axis takes a field of the grid other than nought to nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ACoinsCrossNumberACoinThatLosesNothingTwoRoundsThatAreTheKnockACoinsTickAndRoundOnTheGridAStillFieldAndAStillFieldComingToRest
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace APFSib.RelayAtRestLimit

open APFOne.Coins APFSib.RelayFromRest APFPaper6.TurnRule3

/-- 1. A Gaussian integer as a complex number. -/
def gc (z : GI) : ℂ := ⟨(z.re : ℝ), (z.im : ℝ)⟩

/-- 2. A coin as a two-by-two complex matrix. -/
def toCM (M : M2) : Matrix (Fin 2) (Fin 2) ℂ := !![gc M.a, gc M.b; gc M.c, gc M.d]

/-- 3. The rounds at rest settle to a limit that loses nothing: with one common nonzero factor per round taken off,
the powers of the cube tend to a matrix whose determinant is a unit. -/
def SettlesAtRest (M : M2) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ L : Matrix (Fin 2) (Fin 2) ℂ, IsUnit L.det ∧
    Filter.Tendsto (fun n : ℕ => (c⁻¹ • toCM (mpow M 3)) ^ n) Filter.atTop (nhds L)

/-- 4. The coin's tick loses nothing on the grid: along every axis, only the field that is nought everywhere goes to
the field that is nought everywhere. -/
def TickLosesNothing (M : M2) : Prop :=
  ∀ (k : Fin 3) (ψ : Field), coinTick M k ψ = (fun _ => (gzero, gzero)) → ψ = fun _ => (gzero, gzero)

end APFSib.RelayAtRestLimit
