/-
APF Foundation Ledger — definition node DRAFT (Sib, side pass 16, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 21:55; not gated, not reviewed).
name: APFOccupant_UnderPaper5sRouteTheNumberAsAGaussianModuleTheRingMovesAsLinearMapsARunsActionWalkingBackAPhaseBlindRecordAndReadoutEquivalenceByRecords
title: Under Paper 5's route: the place's number as a Gaussian module, the ring moves as linear maps, a run's action,
 walking back, a phase-blind record, and readout equivalence by records
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 16 (package sha256 79d526c4dc112c4aa5220921cc24fc584586a00ad6c7948d7dbc6055a0cb041e; theorem file sha256 0f895afe13aec7f5da9a3b6f317091648b3f66a7526379506a33ca291d10bb51).
 Carried on the author to this seat, 2026-12-09 21:47 Pacific: "Proceed" (MSG sib 295 asks this seat for a second
 seat). Under record 153 (the K2 readout follows Paper 5's route).
status: SUPPLIED definition. Nothing here is an input.
statement: X n: the place's number, one Gaussian integer per ring. knockL, permL, Move, moveL, Word, act: side pass
 15's moves as Gaussian-linear maps, a run's action with the head done last. undo, walkBack: each move undone, a run
 walked back. PhaseRecord: a record of the number is any proposition that multiplying the number by i leaves
 unchanged (clause 24 taken as what makes a record; record 153). ReadoutEqR: every such record reads the same,
 inside every prefix and suffix, at every number in.
note: Her definitions, moved here unchanged so that the master's theorem file holds no definition. Whether kept
 records (record 124) are exactly the phase-blind records is not shown (the Auditor's check, Sib 295).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_OnTheChainsContextsOfNHeldRingsKnockingOneRingExchangingRingsTheNumberReadInTheComplexNumbersTheirMatricesAndTheRealAlgebraTheyGenerate
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.LinearMap.Basic

set_option autoImplicit false

namespace APFOccupant.Records

open APFOccupant.AnyRings APFOccupant.RingWords APFPaper5.K1.SideAndRing

variable {n : ℕ}

abbrev X (n : ℕ) := Fin n → GaussianInt

def iG : GaussianInt := ⟨0, 1⟩

/-- Knock ring `k`: its entry times `i`. -/
def knockL (k : Fin n) : X n →ₗ[GaussianInt] X n where
  toFun x := Function.update x k (iG * x k)
  map_add' x y := by
    funext j; by_cases h : j = k
    · subst h; simp [mul_add]
    · simp [Function.update_of_ne h]
  map_smul' c x := by
    funext j; by_cases h : j = k
    · subst h; simp; ring
    · simp [Function.update_of_ne h]

/-- Exchange rings by `σ`. -/
def permL (σ : Equiv.Perm (Fin n)) : X n →ₗ[GaussianInt] X n := LinearMap.funLeft GaussianInt GaussianInt σ

inductive Move (n : ℕ) | knock (k : Fin n) | perm (σ : Equiv.Perm (Fin n))

def moveL : Move n → X n →ₗ[GaussianInt] X n
  | .knock k => knockL k
  | .perm σ => permL σ

abbrev Word (n : ℕ) := List (Move n)

/-- A run's action; the head is done last. -/
def act : Word n → X n →ₗ[GaussianInt] X n
  | [] => LinearMap.id
  | m :: w => (moveL m).comp (act w)

/-- **3.** Undoing a move: a knock done three more times; an exchange by the inverse. -/
def undo : Move n → Word n
  | .knock k => [.knock k, .knock k, .knock k]
  | .perm σ => [.perm σ⁻¹]

def walkBack : Word n → Word n
  | [] => []
  | m :: w => walkBack w ++ undo m

/-- A record of the place's number: something read off it that a common phase leaves unchanged (clause 24). -/
def PhaseRecord (r : X n → Prop) : Prop := ∀ y, r (iG • y) ↔ r y

/-- K2's readout equivalence by records: every phase-blind record reads the same, inside every prefix and suffix,
at every number in. -/
def ReadoutEqR (w w' : Word n) : Prop :=
  ∀ (s p : Word n) (x : X n) (r : X n → Prop), PhaseRecord r →
    (r (act (s ++ w ++ p) x) ↔ r (act (s ++ w' ++ p) x))

end APFOccupant.Records
