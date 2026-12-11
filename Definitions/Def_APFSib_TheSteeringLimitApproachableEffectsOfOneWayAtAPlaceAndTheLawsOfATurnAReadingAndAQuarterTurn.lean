/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn
title: The steering limit, its words. For a number held at a place, read as two complex parts: the form of a matrix on a
 vector, a matrix being small in that form, the turn about the third axis, the reading along the second axis; and the
 laws that a family of sets of approachable effects, one set for each situation, may meet: it holds nought and one; it
 is closed under coming as near as one likes; its members are no larger than one in the form; it is closed under a turn
 instrument whose branches turn about the third axis, one of them by a turn that never comes back; under a reading
 along the second axis followed by coins; and under a quarter-turn instrument whose successes turn by a balanced
 quarter turn and whose misses turn about the third axis.
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 06:59 Pacific: "Let's finish effect"; 07:38: "Yes", to this seat's
 option (a), the apparatus condition (each step of a measurement may draw a fresh second way, held at a known start),
 carried as a named condition. This seat's NOTE of 07:19 and its addendum of 07:36. The closure reading's effect clause
 (Def_APFTarget_TwoReadingsOfSaturation…, KSaturationClosure, first conjunct).
status: SUPPLIED definitions, about two by two complex matrices only. Nothing is derived from the inputs, and no world is
 named. The laws are hypotheses for the theorem file; which world meets them is a separate question.
statement: in words.
 1. form A x: the sum of the conjugate of x i, times A i j, times x j.
 2. nsq x: the sum of the squared lengths of the parts of x.
 3. Small δ A: for every x, the length of form A x is at most δ times nsq x.
 4. D u: the matrix with one and u on the diagonal, a turn about the third axis when u has length one.
 5. Py v: one half of the matrix with one on the diagonal, v above it and the conjugate of v below it; for v of length
    one, the effect of reading the second axis turned to v.
 6. PCf E: for every x, form E x is real and between nought and nsq x.
 7. Laws A: the laws above, for a family A of sets of matrices, one for each situation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading

set_option autoImplicit false

open Matrix

namespace APFSib.Steering

/-- Two by two complex matrices. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- 1. The form of a matrix on a vector. -/
def form (A : M2) (x : Fin 2 → ℂ) : ℂ := ∑ i, ∑ j, star (x i) * A i j * x j

/-- 2. The sum of the squared lengths of a vector's parts. -/
def nsq (x : Fin 2 → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

/-- 3. Small in the form. -/
def Small (δ : ℝ) (A : M2) : Prop := ∀ x : Fin 2 → ℂ, ‖form A x‖ ≤ δ * nsq x

/-- 4. The turn about the third axis. -/
def D (u : ℂ) : M2 := !![1, 0; 0, u]

/-- 5. The effect of reading the second axis, turned to `v`. -/
noncomputable def Py (v : ℂ) : M2 := !![1 / 2, v / 2; star v / 2, 1 / 2]

/-- 6. Real in the form, between nought and the vector's own size. -/
def PCf (E : M2) : Prop :=
  ∀ x : Fin 2 → ℂ, (form E x).im = 0 ∧ 0 ≤ (form E x).re ∧ (form E x).re ≤ nsq x

/-- 7. The laws of a family of sets of approachable effects, one set for each situation. -/
structure Laws {S : Type} (A : S → Set M2) : Type where
  zero_mem : ∀ s, (0 : M2) ∈ A s
  one_mem : ∀ s, (1 : M2) ∈ A s
  bnd : ∀ s X, X ∈ A s → Small 1 X
  closed : ∀ s E, (∀ δ : ℝ, 0 < δ → ∃ F ∈ A s, Small δ (F - E)) → E ∈ A s
  n : ℕ
  w : Fin n → ℝ
  u : Fin n → ℂ
  w_nonneg : ∀ j, 0 ≤ w j
  w_sum : ∑ j, w j = 1
  u_unit : ∀ j, ‖u j‖ = 1
  j0 : Fin n
  w0_pos : 0 < w j0
  w0_lt : w j0 < 1
  u0_free : ∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1
  turn : ∀ s (F : Fin n → M2), (∀ j, F j ∈ A s) →
    (∑ j, ((w j : ℝ) : ℂ) • ((D (u j))ᴴ * F j * D (u j))) ∈ A s
  yv : S → ℂ
  yv_unit : ∀ s, ‖yv s‖ = 1
  read : ∀ s (a b : ℝ), (∀ t, ((a : ℝ) : ℂ) • (1 : M2) ∈ A t) → (∀ t, ((b : ℝ) : ℂ) • (1 : M2) ∈ A t) →
    ((a : ℝ) : ℂ) • Py (yv s) + ((b : ℝ) : ℂ) • Py (-(yv s)) ∈ A s
  q : ℝ
  q_pos : 0 < q
  quarter : ∀ s, ∃ Q : M2, Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
    ∃ (m : ℕ) (wS : Fin m → ℝ) (α : Fin m → ℂ) (sS : Fin m → S)
      (m' : ℕ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (sM : Fin m' → S),
      (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, ‖γ j‖ = 1) ∧
      ∀ (FS : Fin m → M2) (FM : Fin m' → M2), (∀ j, FS j ∈ A (sS j)) → (∀ j, FM j ∈ A (sM j)) →
        (∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q)ᴴ * FS j * (D (α j) * Q)) +
          ∑ j, ((wM j : ℝ) : ℂ) • ((D (γ j))ᴴ * FM j * D (γ j))) ∈ A s

end APFSib.Steering
