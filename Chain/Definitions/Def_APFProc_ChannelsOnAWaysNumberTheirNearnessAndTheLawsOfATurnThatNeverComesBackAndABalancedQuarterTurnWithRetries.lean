/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 295, 2026-11-29; not gated, not reviewed)
name: APFProc_ChannelsOnAWaysNumberTheirNearnessAndTheLawsOfATurnThatNeverComesBackAndABalancedQuarterTurnWithRetries
title: Channels on a way's number at a place, read as two complex parts: a channel, the matrix that exchanges the two parts, the channel of a matrix, two channels being near, the channels approached by a family of sets, and the laws that a family of sets of channels, one set for each situation, may meet: the step laws (it holds the channel that leaves every state as it is; at each situation it is closed under a turn instrument whose branches turn about the third axis, one of them by a turn that never comes back, each branch steered on; and under a quarter-turn instrument whose successes turn by a turn about the third axis by one or minus one, a balanced quarter turn and a turn about the third axis, and whose misses turn about the third axis, with or without first exchanging the two parts, each branch steered on from the situation where it ends), and with them closure under coming as near as one likes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 08:21 Pacific: "Proceed as advised"; this seat's RULING of 08:27
 (processes read under the apparatus condition), piece 1. The author, 09:29: "Leave a note for SB in the mailbox and
 then proceed as advised", read by this seat's MSG_221 as Sib's calls 67 to 73 as advised with this seat's two
 riders, the second of which is a turn instrument for each situation. Sib's MSG_218 of 08:41 (reading (ii): a branch
 may end at another place) and MSG_219 of 08:53 (a success is D(α) Q D(±1)). The author, 11:04: "Excellent
 proceed"; this seat's NOTE of 11:16 (evidence: the quarter word's misses after the opposite-side mark exchange the
 two parts, as Sib's NOTE of 08:51 says). Sib's
 Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn (M2, D,
 Small, and the laws for effects, which these laws follow branch for branch).
status: SUPPLIED definitions, about two by two complex matrices only. Nothing is derived from the inputs, and no world
 is named. The laws are hypotheses for the theorem file; which world meets them is a separate question (piece 3 of the
 RULING of 08:27).
statement: in words.
 1. Chan: a map from two by two complex matrices to two by two complex matrices.
 2. swapSides: the matrix with nought on the diagonal and one off it, which exchanges the two parts.
 3. ad M: the channel taking ρ to M ρ Mᴴ.
 4. NearC δ Ψ Φ: for every matrix ρ small in the form with bound one, Ψ ρ - Φ ρ is small in the form with bound δ.
 5. Approached R s: the channels Φ such that for every δ above nought some member of R s is δ-near Φ.
 6. StepLaws C: for a family C of sets of channels, one for each situation:
    (a) the channel leaving every matrix as it is lies in every set;
    (c) at every situation s there is a turn instrument: weights w over n branches, at least nought and summing to
        one; turns u of length one; a branch j0 whose weight is above nought and below one and whose turn never comes
        back; such that for every choice of a member Ψ j of the set at s for each branch, the channel taking ρ to the
        sum over j of w j times Ψ j of D (u j) ρ D (u j)ᴴ is in the set at s;
    (d) there is q above nought such that at every situation s there is a balanced quarter turn Q (unitary, with both
        first-row entries of squared length one half), success branches with weights wS, turns α of length one,
        signs β each one or minus one, and ending situations sS, and miss branches with weights wM, turns γ of length
        one, matrices P each D (γ j) or swapSides times D (γ j), and ending situations sM, all weights at least
        nought, the successes' weight at least q, all weights summing to one, such that for every choice of members
        ΨS j of the set at sS j and ΨM j of the set at sM j, the channel taking ρ to the sum of wS j times ΨS j of
        K ρ Kᴴ with K = D (α j) Q D (β j), and of wM j times ΨM j of P j ρ P jᴴ, is in the set at s.
 7. ProcLaws C: the step laws and
    (b) a channel that, for every δ above nought, has a member of the set δ-near it, is in the set.
note: Pass 295 redraws pass 292's file (row 140, matched by Sib): a miss may exchange the two parts before its turn
 (this seat's NOTE of 11:16 and MSG_231), and nothing else changes. Pass 292 redrew pass 291's file before it was read
 back: the turn instrument is one for each situation (this seat's second rider of MSG_221), and the laws without (b)
 are named StepLaws, so that a family of realizable sets may be asked to meet them and its approached channels shown
 to meet all four. The channels are read on the number
 at the place where each branch ends, carried back by the identification of places (Sib's reading (ii)); the lemma
 naming the turn that identification makes is Sib's, with her piece 2. The sets are not asked to be closed under
 composition, and their members are not asked to be linear. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFProc.Channels

/-- 1. A channel: a map on two by two complex matrices. -/
abbrev Chan : Type := M2 → M2

/-- 2. The matrix that exchanges the two parts. -/
def swapSides : M2 := !![0, 1; 1, 0]

/-- 3. The channel of a matrix. -/
def ad (M : M2) : Chan := fun ρ => M * ρ * Mᴴ

/-- 4. Two channels near on every matrix small in the form with bound one. -/
def NearC (δ : ℝ) (Ψ Φ : Chan) : Prop := ∀ ρ : M2, Small 1 ρ → Small δ (Ψ ρ - Φ ρ)

/-- 5. The channels approached by the members of a family of sets at a situation. -/
def Approached {S : Type} (R : S → Set Chan) (s : S) : Set Chan :=
  {Φ | ∀ δ : ℝ, 0 < δ → ∃ Ψ ∈ R s, NearC δ Ψ Φ}

/-- 6. The step laws of a family of sets of channels, one set for each situation. -/
structure StepLaws {S : Type} (C : S → Set Chan) : Type where
  id_mem : ∀ s, (fun ρ => ρ) ∈ C s
  turn : ∀ s, ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → ℂ) (j0 : Fin n),
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
    (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
    ∀ Ψ : Fin n → Chan, (∀ j, Ψ j ∈ C s) →
      (fun ρ => ∑ j, ((w j : ℝ) : ℂ) • Ψ j (ad (D (u j)) ρ)) ∈ C s
  q : ℝ
  q_pos : 0 < q
  quarter : ∀ s, ∃ Q : M2, Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
    ∃ (m : ℕ) (wS : Fin m → ℝ) (α β : Fin m → ℂ) (sS : Fin m → S)
      (m' : ℕ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2) (sM : Fin m' → S),
      (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, β j = 1 ∨ β j = -1) ∧ (∀ j, ‖γ j‖ = 1) ∧
      (∀ j, P j = D (γ j) ∨ P j = swapSides * D (γ j)) ∧
      ∀ (ΨS : Fin m → Chan) (ΨM : Fin m' → Chan), (∀ j, ΨS j ∈ C (sS j)) → (∀ j, ΨM j ∈ C (sM j)) →
        (fun ρ => ∑ j, ((wS j : ℝ) : ℂ) • ΨS j (ad (D (α j) * Q * D (β j)) ρ) +
          ∑ j, ((wM j : ℝ) : ℂ) • ΨM j (ad (P j) ρ)) ∈ C s

/-- 7. The laws: the step laws, and closure under coming as near as one likes. -/
structure ProcLaws {S : Type} (C : S → Set Chan) : Type extends StepLaws C where
  closed : ∀ s (Φ : Chan), (∀ δ : ℝ, 0 < δ → ∃ Ψ ∈ C s, NearC δ Ψ Φ) → Φ ∈ C s

end APFProc.Channels
