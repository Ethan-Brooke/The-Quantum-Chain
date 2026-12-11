/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_TheSteeringLimitWhoseMissesTurnByAnyUnitaryATurnInstrumentAtEachSituationASignOnSuccessAReadingWithItsContinuationsAndTheApproachedSets
title: The steering limit with misses that turn by any unitary, its words. As the steering limit redrawn (row 142),
 with one change: the quarter-turn instrument's misses turn by any unitary, not only by a turn about the third axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 11:38 Pacific: "Good proceed", to this seat's reply of 11:28 that
 it would widen its law's misses to any unitary next. The builder's NOTE of 11:16 and MSG_231 (after the mark of the
 pair on opposite sides, the quarter word's misses are X times D(gamma), the sides exchanged; this seat's NOTE of
 08:51 says so too); this seat's MSG_232 (agreed, on this side to any unitary). Def_APFSib_TheSteeringLimitRedrawn…
 (row 142), carried with that one change and its namespace moved to APFSib.Steering3; the redrawn file stays as it
 is, read back by the builder.
status: SUPPLIED definitions, about two by two complex matrices only. Nothing is derived from the inputs, and no world is
 named. The laws are hypotheses for the theorem file; which world meets them is a separate question.
statement: in words.
 1. TurnAt A s: a turn instrument at situation s, as in row 142.
 2. StepLaws A: as in row 142, except that the quarter-turn instrument's misses turn by unitaries W j, W j's adjoint
    times W j being one, in place of turns about the third axis.
 3. Laws A: the step laws, and closure under coming as near as one likes.
 4. Approached R s: the matrices that members of R s come as near to as one likes.
note: The misses' operators enter the retry only through their being unitary, so the theorem file's proofs are row
 142's with that one hypothesis read in place of the other. A turn about the third axis is unitary, so every family
 meeting row 142's laws meets these.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFSib.Steering3

/-- 1. A turn instrument at a situation. -/
structure TurnAt {S : Type} (A : S → Set M2) (s : S) : Type where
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
  turn : ∀ F : Fin n → M2, (∀ j, F j ∈ A s) →
    (∑ j, ((w j : ℝ) : ℂ) • ((D (u j))ᴴ * F j * D (u j))) ∈ A s

/-- 2. The step laws of a family of sets of effects, one set for each situation. -/
structure StepLaws {S : Type} (A : S → Set M2) : Type where
  zero_mem : ∀ s, (0 : M2) ∈ A s
  one_mem : ∀ s, (1 : M2) ∈ A s
  bnd : ∀ s X, X ∈ A s → Small 1 X
  turnAt : ∀ s, TurnAt A s
  read : ∀ s, ∃ (v : ℂ) (k : ℕ) (wR : Fin k → ℝ) (pos : Fin k → Bool) (x : Fin k → (Fin 2 → ℂ)) (t : Fin k → S),
    ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
    ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
    ∀ F : Fin k → M2, (∀ j, F j ∈ A (t j)) →
      (∑ j, ((wR j * (form (F j) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)) ∈ A s
  q : ℝ
  q_pos : 0 < q
  quarter : ∀ s, ∃ Q : M2, Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
    ∃ (m : ℕ) (wS : Fin m → ℝ) (α β : Fin m → ℂ) (sS : Fin m → S)
      (m' : ℕ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2) (sM : Fin m' → S),
      (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, β j = 1 ∨ β j = -1) ∧ (∀ j, (Wm j)ᴴ * Wm j = 1) ∧
      ∀ (FS : Fin m → M2) (FM : Fin m' → M2), (∀ j, FS j ∈ A (sS j)) → (∀ j, FM j ∈ A (sM j)) →
        (∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q * D (β j))ᴴ * FS j * (D (α j) * Q * D (β j))) +
          ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * FM j * Wm j)) ∈ A s

/-- 3. The laws: the step laws, and closure under coming as near as one likes. -/
structure Laws {S : Type} (A : S → Set M2) : Type extends StepLaws A where
  closed : ∀ s E, (∀ δ : ℝ, 0 < δ → ∃ F ∈ A s, Small δ (F - E)) → E ∈ A s

/-- 4. What members of `R s` come as near to as one likes. -/
def Approached {S : Type} (R : S → Set M2) (s : S) : Set M2 :=
  {E | ∀ δ : ℝ, 0 < δ → ∃ F ∈ R s, Small δ (F - E)}

end APFSib.Steering3
