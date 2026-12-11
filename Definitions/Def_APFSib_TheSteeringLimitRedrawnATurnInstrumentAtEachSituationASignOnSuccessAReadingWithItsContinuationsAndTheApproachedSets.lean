/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_TheSteeringLimitRedrawnATurnInstrumentAtEachSituationASignOnSuccessAReadingWithItsContinuationsAndTheApproachedSets
title: The steering limit redrawn, its words. A turn instrument at each situation; the step laws of a family of sets
 of effects, one set for each situation: nought and one, members no larger than one in the form, the turn instrument
 at each situation, a reading along a direction of the second axis with its continuations, and a quarter-turn
 instrument whose successes turn by a turn about the third axis, a balanced quarter turn, and a sign; the laws, which
 add closure under coming as near as one likes; and the sets of what a family's members come as near to as one likes.
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 09:48 Pacific: "See note from builder"; 10:00: "Excellent proceed
 let's get as far as we can hear". This seat's RULING RECORD of 09:50: calls 67 to 73 as advised with the builder's
 two riders (MSG_221), call 70 with rider 2: a turn instrument at each situation, and a success may end with D(±1).
 The builder's MSG_222: the laws without closure, and the approached sets. This seat's definition file of the
 morning (APFSib.Steering: form, nsq, Small, D, Py, PCf), which this file imports and does not change.
status: SUPPLIED definitions, about two by two complex matrices only. Nothing is derived from the inputs, and no world is
 named. The laws are hypotheses for the theorem file; which world meets them is a separate question.
statement: in words.
 1. TurnAt A s: a turn instrument at situation s: weights nought or more summing to one, turns about the third axis,
    one branch of weight strictly between nought and one whose turn never comes back, and every continuation at s
    giving a member at s.
 2. StepLaws A: at every situation nought and one are members, every member is at most one in the form, there is a
    turn instrument, there is a reading along a direction v of the second axis whose branches each read v or its
    opposite, leave a known vector of length one, and go on at their own situations, and there is a quarter-turn
    instrument with chance of success at least q, the same q at every situation, whose successes turn by
    D(alpha) Q D(beta) with Q balanced and beta one or minus one, and whose misses turn about the third axis.
 3. Laws A: the step laws, and closure under coming as near as one likes.
 4. Approached R s: the matrices that members of R s come as near to as one likes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFSib.Steering2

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
      (m' : ℕ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (sM : Fin m' → S),
      (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, β j = 1 ∨ β j = -1) ∧ (∀ j, ‖γ j‖ = 1) ∧
      ∀ (FS : Fin m → M2) (FM : Fin m' → M2), (∀ j, FS j ∈ A (sS j)) → (∀ j, FM j ∈ A (sM j)) →
        (∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q * D (β j))ᴴ * FS j * (D (α j) * Q * D (β j))) +
          ∑ j, ((wM j : ℝ) : ℂ) • ((D (γ j))ᴴ * FM j * D (γ j))) ∈ A s

/-- 3. The laws: the step laws, and closure under coming as near as one likes. -/
structure Laws {S : Type} (A : S → Set M2) : Type extends StepLaws A where
  closed : ∀ s E, (∀ δ : ℝ, 0 < δ → ∃ F ∈ A s, Small δ (F - E)) → E ∈ A s

/-- 4. What members of `R s` come as near to as one likes. -/
def Approached {S : Type} (R : S → Set M2) (s : S) : Set M2 :=
  {E | ∀ δ : ℝ, 0 < δ → ∃ F ∈ R s, Small δ (F - E)}

end APFSib.Steering2
