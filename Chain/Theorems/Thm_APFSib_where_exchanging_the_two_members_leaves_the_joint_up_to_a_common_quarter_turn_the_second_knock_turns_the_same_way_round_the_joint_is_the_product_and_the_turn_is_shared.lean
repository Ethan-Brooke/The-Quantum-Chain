/-
APF Foundation Ledger — private research, Sib
name: APFSib_where_exchanging_the_two_members_leaves_the_joint_up_to_a_common_quarter_turn_the_second_knock_turns_the_same_way_round_the_joint_is_the_product_and_the_turn_is_shared
title: Where exchanging the two members leaves the joint up to a common quarter turn, the second knock turns the same way round, the joint is the product, and the turn is shared
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (08:14). Auditor 226 (the sign choice carries the shared turn; a pairing with no second
 action exists). Sib 619's P10 packet (rows to come; Closet 74b2ef7) and the commutant of the knock (rows 3526 and 3538).
status: theorems on supplied definitions, on the commutant of the knock and on the P10 packet's definitions.
statement: The joint of two members is a pairing B, additive in each member, onto one plane, with the first member's
 knock acting on it as i. No action of the second member's knock is assumed, no spanning, and no sign.
 1. The powers of the quarter turn are the four units: one, i, minus one, minus i.
 2. Two exchanges decide it. If exchanging the members leaves the joint up to a power of the quarter turn at the
    pair (i, 1) and at the pair (1 + 2i, 1), the joint is the product of the two numbers times one fixed number.
 3. So at every pair: the second member's knock acts on the joint as multiplication by i, taking the joint's
    reference rest one on the same way round as the first; and the two members share one quarter turn (P10's gloss).
 4. The same from exchange up to a quarter turn at every pair.
 5. The conjugate pairing fails the exchange at (1, 1 + 2i); the product pairing meets it at every pair.
note: Why the pair (1 + 2i, 1). Under the other hypotheses the joint is B(z, w) = z F(w), F additive, and the two
 exchanges fix F(i) = F(1) i. The conjugate pairing turns into its own conjugate under exchange, and 1 + 2i and 1 - 2i
 are not equal up to a unit (5 splits in the Gaussian integers), so that pair tells the two apart; a pair such as
 (1 + i, 1) would not. Under the other hypotheses this premise is equivalent to the shared turn, as Sib 619's
 reading (b) was (Auditor 226): the product pairing meets it. What it would rest on, for the Auditor to classify:
 that no record tells the joint from the exchanged joint (P1, call 7, would then make them one object), and that
 records are blind to a common quarter turn (Auditor 225: past record 153's readout, a premise). Nothing here shows
 either. Still supplied: the one plane at the joint with the first knock as i (Sib 619's reading (a)), and
 additivity in each member. No longer supplied: the sign, and the existence of the second action. No count change
 is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_ExchangingTheTwoMembersLeavesTheJointUpToACommonQuarterTurn
import Definitions.Def_APFSib_TheSharedTurnOnAJointTheProductAndTheConjugatePairingsAndTheTwoSheets
import Theorems.Thm_APFSib_on_K1s_ring_the_rests_span_one_plane_the_knock_is_the_quarter_turn_the_maps_commuting_with_it_are_the_Gaussian_integers_and_a_link_is_a_number_up_to_a_unit_at_each_end

set_option autoImplicit false

namespace APFSib.Exchange

open APFSib.Commutant APFSib.SharedTurn

/-- 1. The powers of the quarter turn are the four units. -/
theorem the_powers_of_the_quarter_turn_are_the_four_units (k : ℕ) :
    turnI ^ k = 1 ∨ turnI ^ k = turnI ∨ turnI ^ k = -1 ∨ turnI ^ k = -turnI := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    have hii : turnI * turnI = -1 := the_quarter_turn_twice_is_the_sign_turned
    rw [pow_succ]
    rcases ih with h | h | h | h <;> rw [h]
    · right; left; ring
    · right; right; left; exact hii
    · right; right; right; ring
    · left; rw [neg_mul, hii, neg_neg]

/-- 2. Two exchanges decide it: at (i, 1) and at (1 + 2i, 1), the joint is the product. -/
theorem two_exchanges_up_to_a_quarter_turn_make_the_joint_the_product
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w)
    (h1 : ∃ k : ℕ, B 1 turnI = turnI ^ k * B turnI 1)
    (h2 : ∃ m : ℕ, B 1 (1 + turnI + turnI) = turnI ^ m * B (1 + turnI + turnI) 1)
    (z w : GaussianInt) : B z w = B 1 1 * z * w := by
  have hz : ∀ z' w', B z' w' = B 1 w' * z' := by
    intro z' w'
    have := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number (B.flip w')).1
      (fun z'' => by simpa only [AddMonoidHom.flip_apply] using hB1 z'' w') z'
    simpa only [AddMonoidHom.flip_apply, mul_comm] using this
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  rw [hz turnI 1] at hk
  rw [hz (1 + turnI + turnI) 1] at hm
  have hadd : B 1 (1 + turnI + turnI) = B 1 1 + B 1 turnI + B 1 turnI := by
    rw [map_add, map_add]
  rw [hadd, hk] at hm
  have hFi : B 1 turnI = B 1 1 * turnI := by
    by_cases hc0 : B 1 1 = 0
    · rw [hk, hc0]; ring
    · have e : B 1 1 * (1 + turnI ^ k * turnI + turnI ^ k * turnI) =
          B 1 1 * (turnI ^ m * (1 + turnI + turnI)) := by
        linear_combination hm
      have e2 := mul_left_cancel₀ hc0 e
      rcases the_powers_of_the_quarter_turn_are_the_four_units k with h | h | h | h <;>
        rcases the_powers_of_the_quarter_turn_are_the_four_units m with g | g | g | g <;>
        rw [h, g] at e2 <;> simp [turnI, Zsqrtd.ext_iff] at e2
      all_goals (rw [hk, h]; ring)
  have hF : ∀ w', B 1 w' = B 1 1 * w' := by
    intro w'
    have hw : w' = w'.re • (1 : GaussianInt) + w'.im • turnI := by ext <;> simp [turnI]
    conv_lhs => rw [hw]
    rw [map_add, map_zsmul, map_zsmul, hFi]
    conv_rhs => rw [hw]
    simp only [zsmul_eq_mul]; ring
  rw [hz, hF]; ring

/-- 3. So the second knock acts on the joint as i, the same way round as the first, and the turn is shared. -/
theorem so_the_second_knock_turns_the_same_way_round_and_the_two_members_share_one_quarter_turn
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w)
    (h1 : ∃ k : ℕ, B 1 turnI = turnI ^ k * B turnI 1)
    (h2 : ∃ m : ℕ, B 1 (1 + turnI + turnI) = turnI ^ m * B (1 + turnI + turnI) 1) :
    (∀ z w, B z (turnI * w) = turnI * B z w) ∧ ShareTheTurn B := by
  have hp := two_exchanges_up_to_a_quarter_turn_make_the_joint_the_product B hB1 h1 h2
  refine ⟨fun z w => ?_, fun z w => ?_⟩
  · rw [hp, hp z w]; ring
  · rw [hp, hp z]; ring

/-- 4. The same from exchange up to a quarter turn at every pair. -/
theorem where_exchange_leaves_the_joint_up_to_a_common_quarter_turn_the_second_knock_turns_the_same_way_round
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w)
    (hex : ExchangeUpToAQuarterTurn B) :
    (∀ z w, B z (turnI * w) = turnI * B z w) ∧ ShareTheTurn B :=
  so_the_second_knock_turns_the_same_way_round_and_the_two_members_share_one_quarter_turn B hB1
    (hex turnI 1) (hex (1 + turnI + turnI) 1)

/-- 5. The conjugate pairing fails the exchange at (1, 1 + 2i); the product pairing meets it. -/
theorem the_conjugate_pairing_fails_the_exchange_and_the_product_pairing_meets_it :
    ¬ ExchangeUpToAQuarterTurn conjPairing ∧ ExchangeUpToAQuarterTurn productPairing := by
  refine ⟨fun h => ?_, fun z w => ⟨0, by simp [productPairing, mul_comm]⟩⟩
  obtain ⟨k, hk⟩ := h 1 (1 + turnI + turnI)
  rcases the_powers_of_the_quarter_turn_are_the_four_units k with g | g | g | g <;>
    rw [g] at hk <;> simp [conjPairing, mirrorMap, turnI, Zsqrtd.ext_iff] at hk

end APFSib.Exchange
