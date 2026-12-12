/-
APF Foundation Ledger — definition node (Sib, K2 readout pass 1, 2026-12-10; not gated, not reviewed)
name: APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
title: For the K2 readout end: a run's walk back on n rings, the two-ended score of a matrix between two numbers, the scores, and the state at a number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 19:31 ("Yes") and 19:42 ("Proceed"), to start the K2 readout end
 (plan step 3, PLAN_inputs_to_Born.md in The-Quantum-Closet). Built on the master's
 Def_APFOccupant_RunsOfRingKnocksAndRingExchangesOnNRingsTheirMatrixAndOneRingPerColumn (RMove, rmat, ract).
status: SUPPLIED definition. Nothing here is an input.
statement: rundo: a knock undone by three knocks, an exchange by its inverse. rwalkBack: a run's moves in
 reverse, each undone. twoEnded x y: the matrix M read as the real part of y-star times M x, a real-linear
 score. scores: every two-ended score. state x: the two-ended score at x and x.
note: Reading a score as a real-linear functional of the readout algebra is Paper 5's form; that the
 occupant's records (record 153: propositions a common phase leaves unchanged) are read by these scores is
 a reading, not shown here. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_RunsOfRingKnocksAndRingExchangesOnNRingsTheirMatrixAndOneRingPerColumn
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option autoImplicit false

namespace APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix Complex

variable {n : ℕ}

/-- Undoing a move: a knock by three more knocks, an exchange by its inverse. -/
def rundo : RMove n → List (RMove n)
  | .knock k => [.knock k, .knock k, .knock k]
  | .exch σ => [.exch σ⁻¹]

/-- Walking a run back: its moves in reverse order, each undone. -/
def rwalkBack : List (RMove n) → List (RMove n)
  | [] => []
  | m :: w => rwalkBack w ++ rundo m

/-- The two-ended score between `x` (in) and `y` (out): the real part of `y* M x`. -/
noncomputable def twoEnded (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun M := (star y ⬝ᵥ (M *ᵥ x)).re
  map_add' M N := by simp [add_mulVec, dotProduct_add]
  map_smul' r M := by simp [smul_mulVec, dotProduct_smul]

/-- The scores: every two-ended score. -/
def scores (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) :=
  Set.range fun p : (Fin n → ℂ) × (Fin n → ℂ) => twoEnded p.1 p.2

/-- The state at a number `x`. -/
noncomputable def state (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ := twoEnded x x

end APFSib.K2Readout
