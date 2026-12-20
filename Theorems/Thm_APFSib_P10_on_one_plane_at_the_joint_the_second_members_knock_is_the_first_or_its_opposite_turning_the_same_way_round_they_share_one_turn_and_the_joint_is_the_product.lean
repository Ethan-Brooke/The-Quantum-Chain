/-
APF Foundation Ledger — private research, Sib
name: APFSib_P10_on_one_plane_at_the_joint_the_second_members_knock_is_the_first_or_its_opposite_turning_the_same_way_round_they_share_one_turn_and_the_joint_is_the_product
title: P10: on one plane at the joint the second member's knock is the first or its opposite; turning the same way round they share one turn, and the joint is the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (07:30; 07:35 "Yes"). P10 (20 November 00:55) with its gloss (inputs diff version 6). The
 commutant of the knock (rows 3526 and 3538): an additive map commutes with the quarter turn exactly when it is
 multiplication by a number; one turning it backwards is a number times the mirror. Record 152 (the joint read through
 joint ways). Record 200 (one orientation). P9 (one two-part number at a place, for a way that keeps no record).
status: theorems on supplied definitions and on the commutant of the knock.
statement: The joint of two members at one place is presented as one plane, the Gaussian integers, with the first
 member's knock as i (reading (a) below). It is reached through a pairing B, additive in each member, spanned by the
 pairs; the first member's knock acts on it as i and the second member's knock acts as an additive map k.
 1. The second knock commutes with the first, and twice it is the sign turned.
 2. A Gaussian integer squaring to minus one is i or minus i.
 3. So the second knock is the first or its opposite.
 4. Turning the same way round as the first (taking the reference rest one on, as the first does), the second knock
    is the first: the two members share one quarter turn (P10's gloss).
 5. And then the joint is the product of the two numbers times one fixed number: pairs of the two numbers and sums
    of such pairs, and nothing more.
 6. Turning the other way round, the joint is the conjugate pairing instead.
 7. Control, two planes: on the joint holding both sheets, product and conjugate, the first member's knock turns
    both sheets, the second turns them opposite ways, and the turn is not shared.
 8. The product pairing meets every hypothesis of 1 to 5.
note: Readings for the Auditor. (a) P9 read at the joint: a family of two members that keeps no record of its
 members (record 154's scope) meets P9's guard, "a way that keeps no record", so at its place it holds one two-part
 number and nothing more; presented here as the Gaussian integers with the first member's knock as i. Statement 7
 shows the reading does the work: with two planes the turn is not shared. (b) Record 200 read on the joint: each
 member's knock takes the joint's reference rest one on the same way round. Statement 6 shows it does the work:
 the other way round gives the conjugate pairing. On file and used: record 152's joint, read through pairs, with each
 member's knock acting on its own member (the pairing's equivariance); additivity in each member (holds move tally
 counts by pushforward; row 1031, Auditor 197). Not shown: that the served receiver's paid futures read the product
 (Seeker 224 finds they do not read its phase). No count change is claimed here; whether P10 leaves the count is the
 Auditor's and the author's. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSharedTurnOnAJointTheProductAndTheConjugatePairingsAndTheTwoSheets
import Theorems.Thm_APFSib_on_K1s_ring_the_rests_span_one_plane_the_knock_is_the_quarter_turn_the_maps_commuting_with_it_are_the_Gaussian_integers_and_a_link_is_a_number_up_to_a_unit_at_each_end

set_option autoImplicit false

namespace APFSib.SharedTurn

open APFSib.Commutant

/-- 1. The second knock commutes with the first, and twice it is the sign turned. -/
theorem the_second_knock_commutes_with_the_first_and_twice_is_the_sign_turned
    (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hspan : AddSubgroup.closure (Set.range fun p : GaussianInt × GaussianInt => B p.1 p.2) = ⊤)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (k : GaussianInt →+ GaussianInt)
    (hB2 : ∀ z w, B z (turnI * w) = k (B z w)) :
    (∀ v, k (turnI * v) = turnI * k v) ∧ ∀ v, k (k v) = -v := by
  constructor
  · have h : k.comp (AddMonoidHom.mulLeft turnI) = (AddMonoidHom.mulLeft turnI).comp k := by
      apply AddMonoidHom.eq_of_eqOn_dense hspan
      rintro _ ⟨⟨z, w⟩, rfl⟩
      simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply]
      rw [← hB1, ← hB2, ← hB2, hB1]
    intro v
    exact congrArg (fun f : GaussianInt →+ GaussianInt => f v) h
  · have h : k.comp k = -(AddMonoidHom.id GaussianInt) := by
      apply AddMonoidHom.eq_of_eqOn_dense hspan
      rintro _ ⟨⟨z, w⟩, rfl⟩
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.id_apply]
      rw [← hB2, ← hB2, ← mul_assoc, the_quarter_turn_twice_is_the_sign_turned, neg_one_mul, map_neg]
    intro v
    exact congrArg (fun f : GaussianInt →+ GaussianInt => f v) h

/-- 2. A Gaussian integer squaring to minus one is i or minus i. -/
theorem a_gaussian_integer_squaring_to_minus_one_is_i_or_minus_i (c : GaussianInt) (h : c * c = -1) :
    c = turnI ∨ c = -turnI := by
  have hre : c.re * c.re - c.im * c.im = -1 := by
    have := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one] at this
    linarith
  have him : c.re * c.im + c.im * c.re = 0 := by
    have := congrArg Zsqrtd.im h
    simpa only [Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.im_one, neg_zero] using this
  have hre0 : c.re = 0 := by
    have hab : c.re * c.im = 0 := by linarith
    rcases mul_eq_zero.1 hab with h0 | h0
    · exact h0
    · rw [h0] at hre
      nlinarith [mul_self_nonneg c.re]
  rw [hre0] at hre
  have him1 : c.im * c.im = 1 := by linarith
  rcases mul_self_eq_one_iff.1 him1 with h1 | h1
  · left
    ext <;> simp [turnI, hre0, h1]
  · right
    ext <;> simp [turnI, hre0, h1]

/-- 3. So the second knock is the first or its opposite. -/
theorem so_the_second_knock_is_the_first_or_its_opposite
    (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hspan : AddSubgroup.closure (Set.range fun p : GaussianInt × GaussianInt => B p.1 p.2) = ⊤)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (k : GaussianInt →+ GaussianInt)
    (hB2 : ∀ z w, B z (turnI * w) = k (B z w)) :
    (∀ v, k v = turnI * v) ∨ ∀ v, k v = -turnI * v := by
  obtain ⟨hc, hsq⟩ := the_second_knock_commutes_with_the_first_and_twice_is_the_sign_turned B hspan hB1 k hB2
  have hk := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number k).1 hc
  have hcc : k 1 * k 1 = -1 := by
    have := hsq 1
    rw [hk (k 1)] at this
    exact this
  rcases a_gaussian_integer_squaring_to_minus_one_is_i_or_minus_i (k 1) hcc with h | h
  · left; intro v; rw [hk v, h]
  · right; intro v; rw [hk v, h]

/-- 4. Turning the same way round as the first, the second knock is the first: one shared quarter turn. -/
theorem turning_the_same_way_round_the_two_members_share_one_quarter_turn
    (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hspan : AddSubgroup.closure (Set.range fun p : GaussianInt × GaussianInt => B p.1 p.2) = ⊤)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (k : GaussianInt →+ GaussianInt)
    (hB2 : ∀ z w, B z (turnI * w) = k (B z w)) (hsame : k 1 = turnI) :
    (∀ v, k v = turnI * v) ∧ ShareTheTurn B := by
  have hk : ∀ v, k v = turnI * v := by
    rcases so_the_second_knock_is_the_first_or_its_opposite B hspan hB1 k hB2 with h | h
    · exact h
    · exfalso
      have h1 := h 1
      rw [hsame, mul_one] at h1
      have := congrArg Zsqrtd.im h1
      simp [turnI] at this
  refine ⟨hk, fun z w => ?_⟩
  rw [hB1, hB2, hk]

/-- 5. Sharing the turn, the joint is the product of the two numbers times one fixed number. -/
theorem sharing_the_turn_the_joint_is_the_product (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (hshare : ShareTheTurn B) (z w : GaussianInt) :
    B z w = B 1 1 * z * w := by
  have hz : ∀ w', B z w' = B 1 w' * z := by
    intro w'
    have := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number (B.flip w')).1
      (fun z' => by simpa only [AddMonoidHom.flip_apply] using hB1 z' w') z
    simpa only [AddMonoidHom.flip_apply, mul_comm] using this
  have hw := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number (B 1)).1
    (fun w' => by rw [← hshare, hB1]) w
  rw [hz, hw]
  ring

/-- 6. Turning the other way round, the joint is the conjugate pairing. -/
theorem turning_the_other_way_round_the_joint_is_the_conjugate_pairing
    (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (hB1 : ∀ z w, B (turnI * z) w = turnI * B z w) (k : GaussianInt →+ GaussianInt)
    (hB2 : ∀ z w, B z (turnI * w) = k (B z w)) (hk : ∀ v, k v = -turnI * v) (z w : GaussianInt) :
    B z w = B 1 1 * z * mirrorMap w := by
  have hz : ∀ w', B z w' = B 1 w' * z := by
    intro w'
    have := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number (B.flip w')).1
      (fun z' => by simpa only [AddMonoidHom.flip_apply] using hB1 z' w') z
    simpa only [AddMonoidHom.flip_apply, mul_comm] using this
  have hw := (a_map_turning_the_quarter_turn_backwards_is_a_number_times_the_mirror (B 1)).1
    (fun w' => by rw [hB2, hk]; ring) w
  rw [hz, hw]
  ring

/-- 7. Control, two planes: on the two sheets the first member's knock turns both sheets, the second turns them
opposite ways, and the turn is not shared. -/
theorem with_two_sheets_the_two_members_turns_differ_and_the_turn_is_not_shared :
    (∀ z w, twoSheets (turnI * z) w = (turnI * (twoSheets z w).1, turnI * (twoSheets z w).2)) ∧
    (∀ z w, twoSheets z (turnI * w) = (turnI * (twoSheets z w).1, -turnI * (twoSheets z w).2)) ∧
    ¬ ShareTheTurn twoSheets := by
  refine ⟨fun z w => ?_, fun z w => ?_, fun h => ?_⟩
  · ext <;> simp [twoSheets, productPairing, conjPairing, mirrorMap, turnI] <;> ring
  · ext <;> simp [twoSheets, productPairing, conjPairing, mirrorMap, turnI] <;> ring
  · have := congrArg (fun p : GaussianInt × GaussianInt => p.2.im) (h 1 1)
    simp [twoSheets, productPairing, conjPairing, mirrorMap, turnI] at this

/-- 8. The product pairing meets every hypothesis of 1 to 5. -/
theorem the_product_pairing_meets_the_hypotheses :
    AddSubgroup.closure (Set.range fun p : GaussianInt × GaussianInt => productPairing p.1 p.2) = ⊤ ∧
    (∀ z w, productPairing (turnI * z) w = turnI * productPairing z w) ∧
    (∀ z w, productPairing z (turnI * w) = AddMonoidHom.mulLeft turnI (productPairing z w)) ∧
    ShareTheTurn productPairing := by
  refine ⟨?_, fun z w => ?_, fun z w => ?_, fun z w => ?_⟩
  · rw [eq_top_iff]
    intro v _
    exact AddSubgroup.subset_closure ⟨(v, 1), by simp [productPairing]⟩
  · simp [productPairing, mul_assoc]
  · simp only [productPairing, AddMonoidHom.coe_mulLeft, AddMonoidHom.mul_apply]; ring
  · simp only [productPairing, AddMonoidHom.mul_apply]; ring

end APFSib.SharedTurn
