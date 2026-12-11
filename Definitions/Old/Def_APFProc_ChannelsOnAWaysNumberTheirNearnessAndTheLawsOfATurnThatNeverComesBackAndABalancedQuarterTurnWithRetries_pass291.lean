/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 291, 2026-11-29; not gated, not reviewed)
name: APFProc_ChannelsOnAWaysNumberTheirNearnessAndTheLawsOfATurnThatNeverComesBackAndABalancedQuarterTurnWithRetries
title: Channels on a way's number at a place, read as two complex parts: a channel, the channel of a matrix, two channels being near, and the laws that a family of sets of channels, one set for each situation, may meet: it holds the channel that leaves every state as it is; it is closed under coming as near as one likes; it is closed under a turn instrument whose branches turn about the third axis, one of them by a turn that never comes back, each branch steered on; and under a quarter-turn instrument whose successes turn by a turn about the third axis by one or minus one, a balanced quarter turn and a turn about the third axis, and whose misses turn about the third axis, each branch steered on from the situation where it ends
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 08:21 Pacific: "Proceed as advised"; this seat's RULING of 08:27
 (processes read under the apparatus condition), piece 1. Sib's MSG_218 of 08:41: a process may end at another
 place, read up to the identification of places by even steps (reading (ii)). Sib's
 Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn (M2, D,
 Small, and the laws for effects, which these laws follow branch for branch). Sib's MSG_219 of 08:53 and her NOTE of
 08:51: in the one world's quarter word a success is D(α) Q D(±1), so the success turn here carries a sign β.
status: SUPPLIED definitions, about two by two complex matrices only. Nothing is derived from the inputs, and no world
 is named. The laws are hypotheses for the theorem file; which world meets them is a separate question (piece 3 of the
 RULING of 08:27).
statement: in words.
 1. Chan: a map from two by two complex matrices to two by two complex matrices.
 2. ad M: the channel taking ρ to M ρ Mᴴ.
 3. NearC δ Ψ Φ: for every matrix ρ small in the form with bound one, Ψ ρ - Φ ρ is small in the form with bound δ.
 4. ProcLaws C: for a family C of sets of channels, one for each situation:
    (a) the channel leaving every matrix as it is lies in every set;
    (b) a channel that, for every δ above nought, has a member of the set δ-near it, is in the set;
    (c) there is a turn instrument: weights w over n branches, at least nought and summing to one; turns u of length
        one; a branch j0 whose weight is above nought and below one and whose turn never comes back; and for every
        situation s and every choice of a member Ψ j of the set at s for each branch, the channel taking ρ to the
        sum over j of w j times Ψ j of D (u j) ρ D (u j)ᴴ is in the set at s;
    (d) there is q above nought such that at every situation s there is a balanced quarter turn Q (unitary, with both
        first-row entries of squared length one half), success branches with weights wS, turns α of length one,
        signs β each one or minus one, and ending situations sS, and miss branches with weights wM, turns γ of length
        one and ending situations sM, all weights at least nought, the successes' weight at least q, all weights
        summing to one, such that for every choice of members ΨS j of the set at sS j and ΨM j of the set at sM j,
        the channel taking ρ to the sum of wS j times ΨS j of K ρ Kᴴ with K = D (α j) Q D (β j), and of wM j times
        ΨM j of D (γ j) ρ D (γ j)ᴴ, is in the set at s.
note: The channels are read on the number at the place where each branch ends, carried back by the identification of
 places (Sib's reading (ii)); the lemma naming the turn that identification makes is Sib's, with her piece 2. The
 sets are not asked to be closed under composition, and their members are not asked to be linear. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFProc.Channels

/-- 1. A channel: a map on two by two complex matrices. -/
abbrev Chan : Type := M2 → M2

/-- 2. The channel of a matrix. -/
def ad (M : M2) : Chan := fun ρ => M * ρ * Mᴴ

/-- 3. Two channels near on every matrix small in the form with bound one. -/
def NearC (δ : ℝ) (Ψ Φ : Chan) : Prop := ∀ ρ : M2, Small 1 ρ → Small δ (Ψ ρ - Φ ρ)

/-- 4. The laws of a family of sets of channels, one set for each situation. -/
structure ProcLaws {S : Type} (C : S → Set Chan) : Type where
  id_mem : ∀ s, (fun ρ => ρ) ∈ C s
  closed : ∀ s (Φ : Chan), (∀ δ : ℝ, 0 < δ → ∃ Ψ ∈ C s, NearC δ Ψ Φ) → Φ ∈ C s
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
  turn : ∀ s (Ψ : Fin n → Chan), (∀ j, Ψ j ∈ C s) →
    (fun ρ => ∑ j, ((w j : ℝ) : ℂ) • Ψ j (ad (D (u j)) ρ)) ∈ C s
  q : ℝ
  q_pos : 0 < q
  quarter : ∀ s, ∃ Q : M2, Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
    ∃ (m : ℕ) (wS : Fin m → ℝ) (α β : Fin m → ℂ) (sS : Fin m → S)
      (m' : ℕ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (sM : Fin m' → S),
      (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, β j = 1 ∨ β j = -1) ∧ (∀ j, ‖γ j‖ = 1) ∧
      ∀ (ΨS : Fin m → Chan) (ΨM : Fin m' → Chan), (∀ j, ΨS j ∈ C (sS j)) → (∀ j, ΨM j ∈ C (sM j)) →
        (fun ρ => ∑ j, ((wS j : ℝ) : ℂ) • ΨS j (ad (D (α j) * Q * D (β j)) ρ) +
          ∑ j, ((wM j : ℝ) : ℂ) • ΨM j (ad (D (γ j)) ρ)) ∈ C s

end APFProc.Channels
