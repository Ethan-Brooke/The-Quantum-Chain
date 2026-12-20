/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, 2026-12-20; research, record 196)
name: APFBuilder_like_members_a_quarter_turn_of_both_is_a_half_turn_of_the_joint_exactly_when_the_two_turns_agree_and_exchange_with_one_fixed_number_gives_the_shared_turn
title: Like members: a quarter turn of both is a half turn of the joint exactly when the two turns agree, and exchange
 with one fixed number gives the shared turn
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-20 12:02 Pacific ("Yes, or can we get just derive this does it need a
 ruling?") and 12:07 ("C"), on this seat's tee-up of 12:04 (way C: the two members at one place are alike, a quarter
 turn of both is a half turn of the joint). Rows 3630 and 3631 (P10 at one live pair). Sib 546's sentence (a joint
 beside itself with both members knocked once leaves nothing) and Sib 583 (the shared turn is the half turn on P10's
 sector). Sib 620's swap packet (exchange up to a quarter turn at each pair). Seeker 311 (the exchanged store).
status: RESEARCH. It uses the definitions of row 3630 and the theorems of row 3631.
statement: For a joint B, additive in each member, valued in the Gaussian integers, with the first member's knock
 acting on it as i:
 1. At a pair, a quarter turn of both members is a half turn of the joint exactly when the two turns agree there.
    With row 3631's statement 2, one live pair of like members gives the shared turn everywhere.
 2. If exchanging the two members changes the joint by one fixed number at every pair, the joint shares the turn.
 3. Seeker 311's exchanged store i z conj(w) meets no exchange law with one fixed number.
 4. In Seeker 311's exchanged store a quarter turn of both members changes nothing.
note: Statement 1 is way C of the tee-up of 12:04 typed as an equivalence; it restates P10's shared turn and does not
 derive it. Statement 2 differs from Sib 620's swap packet, whose unit may change from pair to pair. No count change is
 claimed: P10 stays charged once, at pairOf. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_P10_at_one_live_pair_the_two_turns_differ_by_one_number_times_the_conjugate_so_one_pair_settles_the_shared_turn_and_on_the_receiver_exchange_cannot

set_option autoImplicit false


namespace APFBuilder.LikeMembers

open APFSib.Commutant APFSib.SharedTurn APFBuilder.OneLivePair

/-- A common quarter turn of both members is a half turn of the joint exactly when the two turns agree there. -/
theorem common_turn_is_a_half_turn_iff (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (z w : GaussianInt) :
    B (turnI * z) (turnI * w) = -B z w ↔ B (turnI * z) w = B z (turnI * w) := by
  have h2 : turnI * turnI = -1 := the_quarter_turn_twice_is_the_sign_turned
  rw [hB1 z (turnI * w), hB1 z w]
  constructor
  · intro h
    linear_combination turnI * h - (B z (turnI * w)) * h2
  · intro h
    linear_combination (-turnI) * h + (B z w) * h2

/-- Exchange with one fixed number at every pair gives the shared turn. -/
theorem exchange_with_one_fixed_number_gives_the_shared_turn (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (c : GaussianInt)
    (hx : ∀ z w, B z w = c * B w z) : ShareTheTurn B := by
  intro z w
  rw [hB1, hx z (turnI * w), hB1 w z, hx z w]
  ring

/-- The exchanged store meets no exchange law with one fixed number. -/
theorem the_exchanged_store_meets_no_fixed_exchange (c : GaussianInt) :
    ¬ ∀ z w, exchangedStore z w = c * exchangedStore w z := by
  intro h
  have hs := exchange_with_one_fixed_number_gives_the_shared_turn exchangedStore
    the_exchanged_store_has_the_first_turn_and_never_shares_it.1 c h
  have h1 : (1 : GaussianInt) ≠ 0 := one_ne_zero
  exact the_exchanged_store_has_the_first_turn_and_never_shares_it.2 1 1 h1 h1 (hs 1 1)

/-- In the exchanged store a common quarter turn of both members changes nothing. -/
theorem in_the_exchanged_store_a_common_turn_changes_nothing (z w : GaussianInt) :
    exchangedStore (turnI * z) (turnI * w) = exchangedStore z w := by
  ext <;> simp [exchangedStore, mirrorMap, turnI] <;> ring

end APFBuilder.LikeMembers
