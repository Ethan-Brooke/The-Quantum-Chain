/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, 2026-12-20; research, record 196)
name: APFBuilder_P10_at_one_live_pair_the_two_turns_differ_by_one_number_times_the_conjugate_so_one_pair_settles_the_shared_turn_and_on_the_receiver_exchange_cannot
title: P10 at one live pair: the two turns differ by one number times the conjugate, so one pair settles the shared
 turn, and on the receiver exchange cannot
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-20 11:39 Pacific: "Follow up on the auditors lead on10". Auditor 226 (for a
 Gaussian biadditive joint with the first turn fixed, B(iz,w) - B(z,iw) = [B(i,1) - B(1,i)] conj(w) z, so one pair
 with both members nonzero settles the shared turn). Auditor 228 (the two-entry test (B(a,a), B(ia,a)) against
 (B(a,a), B(a,ia)) up to one common quarter-turn power; at a nonzero pair, invariance under (iz, -iw) is the shared
 turn; on the receiver's heading pairs the exchanged store passes all sixteen exchanges up to a quarter turn).
 Seeker 311 (the ordinary and exchanged stores; at the reference 1 + i, turning the second ring gives -2 against
 +2). Sib 623 (exchange cannot settle P10's sign on the receiver). The author's ruling of 19 November (what is held
 sits between two places and each end sees its turn the other way round). Sib's P10 packet (rows 3564 and 3568) and
 the commutant of the knock (rows 3526 and 3538).
status: RESEARCH. The two definitions it uses are in the companion definitions file.
statement: For a joint B, additive in each member, valued in the Gaussian integers, with the first member's knock
 acting on it as i:
 1. The defect of the second turn: B(iz,w) - B(z,iw) = [B(i,1) - B(1,i)] times conj(w) times z.
 2. So one live pair settles it: if the two turns agree at one pair with both numbers nonzero, they agree at every
    pair, and B shares the turn (P10's gloss).
 3. A turn seen the other way round at the far end, (z, w) to (iz, -iw), leaves the joint at a pair exactly when the
    two turns agree at that pair. So the ruling of 19 November, carried to the joint, is the shared turn itself and
    gives no ground apart from it.
 4. The two-entry test at a number a, (B(a,a), B(ia,a)) against (B(a,a), B(a,ia)) up to one common power of i, is
    exactly the agreement of the two turns at (a, a).
 5. So at any nonzero a the two-entry test is equivalent to sharing the turn.
 6. The exchanged store i z conj(w) has the first turn, and at every pair of nonzero numbers its two turns differ:
    it never shares the turn.
 7. At the receiver's reference a = 1 + i: both stores read 2i at (a, a) and -2 after the first member's turn; after
    the second member's turn the product reads -2 and the exchanged store +2 (Seeker 311's signed trial).
 8. On the receiver's sixteen pairs, each number a power of i times 1 + i, the product is unchanged by exchanging the
    two members and the exchanged store is unchanged or negated: exchange up to a quarter turn holds for both, so it
    cannot tell them apart there, while the one-pair test of 1 and 2 does at every pair.
note: What this leaves, read by this seat. P10's sign is one fact at one live pair: at the receiver's reference, does
 the second ring's turn before storage read as the first ring's (-2) or the other way round (+2)? Seeker 311 executed
 both continuations at the original price, and nothing on file selects one. The 19 November ruling is the same fact
 (statement 3). Still supplied: that the physical joint is one Gaussian plane, additive in each member, with the first
 knock acting as i (Auditor 226 (a)). No count change is claimed: P10 stays charged once, at pairOf. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheExchangedStoreAndTheReceiversReferenceNumber
import Theorems.Thm_APFSib_on_K1s_ring_the_rests_span_one_plane_the_knock_is_the_quarter_turn_the_maps_commuting_with_it_are_the_Gaussian_integers_and_a_link_is_a_number_up_to_a_unit_at_each_end
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFBuilder.OneLivePair

open APFSib.Commutant APFSib.SharedTurn

/-- **1. The defect of the second turn.** With the first turn fixed, the two turns differ at (z, w) by one number,
`B(i,1) - B(1,i)`, times the conjugate of `w` times `z`. -/
theorem the_defect_of_the_second_turn (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (z w : GaussianInt) :
    B (turnI * z) w - B z (turnI * w) = (B turnI 1 - B 1 turnI) * mirrorMap w * z := by
  have hz : ∀ z' w', B z' w' = B 1 w' * z' := by
    intro z' w'
    have := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number (B.flip w')).1
      (fun z'' => by simpa only [AddMonoidHom.flip_apply] using hB1 z'' w') z'
    simpa only [AddMonoidHom.flip_apply, mul_comm] using this
  let G : GaussianInt →+ GaussianInt :=
    (AddMonoidHom.mulLeft turnI).comp (B 1) - (B 1).comp (AddMonoidHom.mulLeft turnI)
  have key : ∀ v, G v = turnI * B 1 v - B 1 (turnI * v) := fun v => rfl
  have h2 : turnI * turnI = -1 := the_quarter_turn_twice_is_the_sign_turned
  have hG : ∀ v, G (turnI * v) = -(turnI * G v) := by
    intro v
    rw [key, key]
    have hii : turnI * (turnI * v) = -v := by rw [← mul_assoc, h2, neg_one_mul]
    rw [hii, map_neg]
    linear_combination (B 1 v) * h2
  have hGw := (a_map_turning_the_quarter_turn_backwards_is_a_number_times_the_mirror G).1 hG w
  have hG1 : G 1 = B turnI 1 - B 1 turnI := by
    rw [key, mul_one]
    have h := hB1 1 1
    rw [mul_one] at h
    rw [h]
  calc B (turnI * z) w - B z (turnI * w) = B 1 w * (turnI * z) - B 1 (turnI * w) * z := by
        rw [hz (turnI * z) w, hz z (turnI * w)]
    _ = (turnI * B 1 w - B 1 (turnI * w)) * z := by ring
    _ = G w * z := by rw [key]
    _ = G 1 * mirrorMap w * z := by rw [hGw]
    _ = (B turnI 1 - B 1 turnI) * mirrorMap w * z := by rw [hG1]

/-- The conjugate of a nonzero number is nonzero. -/
theorem the_mirror_of_a_nonzero_number_is_nonzero {w : GaussianInt} (hw : w ≠ 0) : mirrorMap w ≠ 0 := by
  intro h
  apply hw
  have hre := congrArg Zsqrtd.re h
  have him := congrArg Zsqrtd.im h
  simp [mirrorMap] at hre him
  ext
  · simpa using hre
  · simpa using him

/-- **2. One live pair settles it.** If the two turns agree at one pair with both numbers nonzero, the joint shares
the turn at every pair. -/
theorem one_live_pair_settles_the_shared_turn (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : B (turnI * z) w = B z (turnI * w)) : ShareTheTurn B := by
  have hd := the_defect_of_the_second_turn B hB1 z w
  rw [h, sub_self] at hd
  have hc : B turnI 1 - B 1 turnI = 0 := by
    rcases mul_eq_zero.1 hd.symm with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (the_mirror_of_a_nonzero_number_is_nonzero hw)
    · exact absurd h1 hz
  intro z' w'
  have := the_defect_of_the_second_turn B hB1 z' w'
  rw [hc, zero_mul, zero_mul] at this
  exact sub_eq_zero.1 this

/-- **3. A turn seen the other way round at the far end.** Taking `(z, w)` to `(iz, -iw)` leaves the joint at that
pair exactly when the two turns agree there. -/
theorem a_turn_seen_the_other_way_round_at_the_far_end_leaves_the_joint_exactly_when_the_two_turns_agree
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w)
    (z w : GaussianInt) :
    B (turnI * z) (-(turnI * w)) = B z w ↔ B (turnI * z) w = B z (turnI * w) := by
  have h2 : turnI * turnI = -1 := the_quarter_turn_twice_is_the_sign_turned
  rw [map_neg, hB1 z (turnI * w), hB1 z w]
  constructor
  · intro h
    linear_combination (-turnI) * h - (B z (turnI * w)) * h2
  · intro h
    linear_combination turnI * h - (B z w) * h2

/-- **4. The two-entry test.** The ordered readings `(B(a,a), B(ia,a))` and `(B(a,a), B(a,ia))` agree up to one
common power of `i` exactly when the two turns agree at `(a, a)`. -/
theorem the_two_entry_test_is_the_agreement_of_the_two_turns (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (a : GaussianInt) :
    (∃ k : ℕ, B a a = turnI ^ k * B a a ∧ B (turnI * a) a = turnI ^ k * B a (turnI * a)) ↔
      B (turnI * a) a = B a (turnI * a) := by
  have hi : turnI ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.im h
    simp [turnI] at this
  constructor
  · rintro ⟨k, h1, h2⟩
    by_cases h0 : B a a = 0
    · have hl : B (turnI * a) a = 0 := by rw [hB1, h0, mul_zero]
      rw [hl] at h2 ⊢
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact absurd h3 (pow_ne_zero k hi)
      · exact h3.symm
    · have hk : turnI ^ k = 1 := by
        have h4 : (turnI ^ k - 1) * B a a = 0 := by
          rw [sub_mul, one_mul, ← h1, sub_self]
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact sub_eq_zero.1 h5
        · exact absurd h5 h0
      rw [h2, hk, one_mul]
  · intro h
    exact ⟨0, by rw [pow_zero, one_mul], by rw [pow_zero, one_mul, h]⟩

/-- **5. At any nonzero number the two-entry test is the shared turn.** -/
theorem at_any_nonzero_number_the_two_entry_test_is_the_shared_turn
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w)
    {a : GaussianInt} (ha : a ≠ 0) :
    (∃ k : ℕ, B a a = turnI ^ k * B a a ∧ B (turnI * a) a = turnI ^ k * B a (turnI * a)) ↔ ShareTheTurn B := by
  rw [the_two_entry_test_is_the_agreement_of_the_two_turns B hB1 a]
  exact ⟨one_live_pair_settles_the_shared_turn B hB1 ha ha, fun h => h a a⟩

/-- **6. The exchanged store has the first turn, and at every pair of nonzero numbers its two turns differ.** -/
theorem the_exchanged_store_has_the_first_turn_and_never_shares_it :
    (∀ z w, exchangedStore (turnI * z) w = turnI * exchangedStore z w) ∧
    ∀ z w : GaussianInt, z ≠ 0 → w ≠ 0 →
      exchangedStore (turnI * z) w ≠ exchangedStore z (turnI * w) := by
  have hB1 : ∀ z w, exchangedStore (turnI * z) w = turnI * exchangedStore z w := by
    intro z w
    ext <;> first | (simp [exchangedStore, mirrorMap, turnI]; done) | (simp [exchangedStore, mirrorMap, turnI]; ring)
  refine ⟨hB1, fun z w hz hw h => ?_⟩
  have hs := one_live_pair_settles_the_shared_turn exchangedStore hB1 hz hw h 1 1
  have := congrArg Zsqrtd.re hs
  simp [exchangedStore, mirrorMap, turnI] at this

/-- **7. At the receiver's reference `1 + i`.** Both stores read `2i` at `(a, a)` and `-2` after the first member's
turn; after the second member's turn the product reads `-2` and the exchanged store `+2`. -/
theorem at_the_receivers_reference_the_two_stores_part_on_the_second_turn :
    productPairing refNum refNum = ⟨0, 2⟩ ∧ exchangedStore refNum refNum = ⟨0, 2⟩ ∧
    productPairing (turnI * refNum) refNum = ⟨-2, 0⟩ ∧ exchangedStore (turnI * refNum) refNum = ⟨-2, 0⟩ ∧
    productPairing refNum (turnI * refNum) = ⟨-2, 0⟩ ∧ exchangedStore refNum (turnI * refNum) = ⟨2, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [productPairing, exchangedStore, mirrorMap, refNum, turnI, Zsqrtd.ext_iff]

/-- **8. On the receiver's sixteen pairs exchange cannot tell the stores apart.** For numbers that are powers of `i`
times `1 + i`, exchanging the two members leaves the product unchanged and the exchanged store unchanged or
negated. -/
theorem on_the_receivers_sixteen_pairs_exchange_up_to_a_quarter_turn_holds_for_both_stores (j l : Fin 4) :
    productPairing (turnI ^ (l : ℕ) * refNum) (turnI ^ (j : ℕ) * refNum) =
      productPairing (turnI ^ (j : ℕ) * refNum) (turnI ^ (l : ℕ) * refNum) ∧
    (exchangedStore (turnI ^ (l : ℕ) * refNum) (turnI ^ (j : ℕ) * refNum) =
        exchangedStore (turnI ^ (j : ℕ) * refNum) (turnI ^ (l : ℕ) * refNum) ∨
      exchangedStore (turnI ^ (l : ℕ) * refNum) (turnI ^ (j : ℕ) * refNum) =
        -exchangedStore (turnI ^ (j : ℕ) * refNum) (turnI ^ (l : ℕ) * refNum)) := by
  refine ⟨by simp only [productPairing, AddMonoidHom.mul_apply]; ring, ?_⟩
  fin_cases j <;> fin_cases l <;>
    simp [exchangedStore, mirrorMap, refNum, turnI, pow_succ, Zsqrtd.ext_iff]

end APFBuilder.OneLivePair
