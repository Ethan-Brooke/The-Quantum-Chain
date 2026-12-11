/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_TheTupleLawsFamiliesOfSetsOfKOutcomeTuplesTheLeafTurnReadingAndQuarterLawsOutcomeByOutcomeAWeakLawOfAStrengthAndTheApproachedTuples
title: The tuple laws: for families of sets of k-outcome tuples of matrices, one set for each situation, the leaf law,
 the turn, reading and quarter laws applied outcome by outcome with one instrument, a weak law of a given strength, the
 laws with closure, and the tuples that members come as near to as one likes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:16 Pacific: "proceed". This seat's coordination NOTE (15:55), piece
 M1: "The Def goes to the builder before any proof is built on it." The builder's MSG_249 (18:31): let the weak law
 allow more than one strength; and MSG_251 (19:06): a weak law of the form "an instrument at each situation each of
 whose branches is a turn about the third axis times K₊/√2 or K₋/√2, of strength p along the third axis" is all M3
 needs. The step laws of the effect side (APFSib.Steering3: TurnAt, StepLaws, Laws, Approached), whose forms this file
 repeats outcome by outcome.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words. Throughout, a k-tuple is a map from Fin k to 2 × 2 complex matrices, and B s is a set of k-tuples.
 1. leafTup o: the tuple with 1 at outcome o and 0 at every other.
 2. wk p b: the weak reading's filter of strength p along the third axis, diag(√p, √(1 − p)) on one outcome and
    diag(√(1 − p), √p) on the other.
 3. TupTurnAt B s: a turn instrument at s, as in TurnAt, whose sandwich of members at s is a member at s, outcome by
    outcome.
 4. TupWeakAt B p s: a weak reading of strength p at s. It has finitely many branches, each with a weight, a unit
    number θ, an outcome b and a next situation. The weights are not negative and sum to one over each outcome. A
    member is given at each branch's next situation, and the sum of the weights times (D(θ)·wk p b)ᴴ G (D(θ)·wk p b),
    taken outcome by outcome, is a member at s.
 5. TupStepLaws B: every leaf tuple is a member; every member's every entry is within 1; at each situation a turn
    instrument, a reading and a quarter-turn instrument, each in the effect side's form, act on members outcome by
    outcome.
 6. HasWeak B p: at every situation, a weak reading of strength p.
 7. TupLaws B: the step laws, and closure under coming as near as one likes, outcome by outcome.
 8. TupApproached R s: the tuples that members of R s come as near to as one likes, at every outcome.
note: The weak law is stated for one strength at a time, so a family may meet it for one strength or several (MSG_249).
 The world's weak gadget (row 159) has the form of 4 with p = 2/3: two branches of each outcome, weight a half each,
 their unit numbers the gadget's phases. Branches of the turn, reading and quarter-turn instruments may end at other
 situations only where the effect side's laws allow it. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitWhoseMissesTurnByAnyUnitaryATurnInstrumentAtEachSituationASignOnSuccessAReadingWithItsContinuationsAndTheApproachedSets

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFSib.Tuple

/-- 1. The tuple with 1 at outcome `o` and 0 at every other. -/
def leafTup {k : ℕ} (o : Fin k) : Fin k → M2 := fun o' => if o' = o then 1 else 0

/-- 2. The weak reading's filter of strength `p` along the third axis, on its two outcomes. -/
noncomputable def wk (p : ℝ) (b : Bool) : M2 :=
  if b then !![((Real.sqrt p : ℝ) : ℂ), 0; 0, ((Real.sqrt (1 - p) : ℝ) : ℂ)]
  else !![((Real.sqrt (1 - p) : ℝ) : ℂ), 0; 0, ((Real.sqrt p : ℝ) : ℂ)]

/-- 3. A turn instrument at a situation, acting on members outcome by outcome. -/
structure TupTurnAt {S : Type} {k : ℕ} (B : S → Set (Fin k → M2)) (s : S) : Type where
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
  turn : ∀ G : Fin n → (Fin k → M2), (∀ j, G j ∈ B s) →
    (fun o => ∑ j, ((w j : ℝ) : ℂ) • ((D (u j))ᴴ * G j o * D (u j))) ∈ B s

/-- 4. A weak reading of strength `p` at a situation, acting on members outcome by outcome. -/
def TupWeakAt {S : Type} {k : ℕ} (B : S → Set (Fin k → M2)) (p : ℝ) (s : S) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (θ : Fin m → ℂ) (b : Fin m → Bool) (t : Fin m → S),
    (∀ j, 0 ≤ w j) ∧ (∀ j, ‖θ j‖ = 1) ∧
    ∑ j, (if b j then w j else 0) = 1 ∧ ∑ j, (if b j then 0 else w j) = 1 ∧
    ∀ G : Fin m → (Fin k → M2), (∀ j, G j ∈ B (t j)) →
      (fun o => ∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * G j o * (D (θ j) * wk p (b j)))) ∈ B s

/-- 5. The step laws of a family of sets of k-tuples. -/
structure TupStepLaws {S : Type} {k : ℕ} (B : S → Set (Fin k → M2)) : Type where
  leaf_mem : ∀ s (o : Fin k), leafTup o ∈ B s
  bnd : ∀ s G, G ∈ B s → ∀ o, Small 1 (G o)
  turnAt : ∀ s, TupTurnAt B s
  read : ∀ s, ∃ (v : ℂ) (n : ℕ) (wR : Fin n → ℝ) (pos : Fin n → Bool) (x : Fin n → (Fin 2 → ℂ)) (t : Fin n → S),
    ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
    ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
    ∀ G : Fin n → (Fin k → M2), (∀ j, G j ∈ B (t j)) →
      (fun o => ∑ j, ((wR j * (form (G j o) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)) ∈ B s
  q : ℝ
  q_pos : 0 < q
  quarter : ∀ s, ∃ Q : M2, Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
    ∃ (m : ℕ) (wS : Fin m → ℝ) (α β : Fin m → ℂ) (sS : Fin m → S)
      (m' : ℕ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2) (sM : Fin m' → S),
      (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, β j = 1 ∨ β j = -1) ∧ (∀ j, (Wm j)ᴴ * Wm j = 1) ∧
      ∀ (GS : Fin m → (Fin k → M2)) (GM : Fin m' → (Fin k → M2)), (∀ j, GS j ∈ B (sS j)) → (∀ j, GM j ∈ B (sM j)) →
        (fun o => ∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q * D (β j))ᴴ * GS j o * (D (α j) * Q * D (β j))) +
          ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * GM j o * Wm j)) ∈ B s

/-- 6. A weak reading of strength `p` at every situation. -/
def HasWeak {S : Type} {k : ℕ} (B : S → Set (Fin k → M2)) (p : ℝ) : Prop := ∀ s, TupWeakAt B p s

/-- 7. The laws: the step laws, and closure under coming as near as one likes, outcome by outcome. -/
structure TupLaws {S : Type} {k : ℕ} (B : S → Set (Fin k → M2)) : Type extends TupStepLaws B where
  closed : ∀ s (E : Fin k → M2), (∀ δ : ℝ, 0 < δ → ∃ G ∈ B s, ∀ o, Small δ (G o - E o)) → E ∈ B s

/-- 8. What members of `R s` come as near to as one likes, at every outcome. -/
def TupApproached {S : Type} {k : ℕ} (R : S → Set (Fin k → M2)) (s : S) : Set (Fin k → M2) :=
  {E | ∀ δ : ℝ, 0 < δ → ∃ G ∈ R s, ∀ o, Small δ (G o - E o)}

end APFSib.Tuple
