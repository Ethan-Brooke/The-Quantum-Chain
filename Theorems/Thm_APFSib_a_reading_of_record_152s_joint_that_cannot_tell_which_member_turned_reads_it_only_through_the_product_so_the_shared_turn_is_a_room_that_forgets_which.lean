/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_reading_of_record_152s_joint_that_cannot_tell_which_member_turned_reads_it_only_through_the_product_so_the_shared_turn_is_a_room_that_forgets_which
title: A reading of record 152's joint that cannot tell which member turned reads it only through the product; so
 the shared turn is a room that forgets which member turned
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 20:21 Pacific: "follow lead", of this seat's lead of 20:19 (Sib 554 §3): with
 B01, a room that is the same whichever member turned would give the shared turn on the joint as the room holds it.
 Auditor 199: on the assembled grid, the first-factor and second-factor turns of the raw pair assemble to literally
 the same room, and no function of that room recovers the label. Seeker 223 (`noHomeDecoder`): with a fixed
 compensation, checking either home reaches the same complete room. Seekers 222 and 223: a mark score on the two
 held rings takes opposite signs on the two turns. The 00:55 ruling (20 November, HST) and Sib 546 (rows 2280 and
 2284).
status: PROVED (standard axioms). On record 152's joint as Sib 546 types it (four whole coefficients). Every reading
 is an additive map from the joint to any additive group; nothing here says which readings the room makes.
statement: (1) The two members' turns of any joint differ by a joint the product reads as nought. (2) Every joint
 the product reads as nought is the two turns of one joint told apart. (3) For any additive reading of the joint:
 it gives the same value to the two members' turns of every joint exactly when it reads the joint only through the
 product (joints with one product reading read alike). (4) An additive reading that cannot tell which member turned
 holds alike exactly the joints the product holds alike when, and only when, it tells apart every two joints of
 different products. (5) Control: the mark score of Seekers 222 and 223, the joint summed against the rows (1, -1)
 and (1, 1), is an additive reading that tells the two turns of the pair of 1 + i apart, +2 against -2.
note: What it shows. The shared turn of the 00:55 ruling, as an identification closed under sums, is exactly this:
 the room's additive reading of a joint is the same whichever member turned. With B01 (objects no record tells
 apart are one), such a room holds the joint as its product, and "nothing more" is the further statement that the
 room tells apart every two products. What it does not show: that the room's reading of a joint is additive; that
 the room forgets which member turned for every joint (Auditor 199 and Seeker 223 show it at named cuts, for the
 factor and home labels, and the mark score shows the opposite for the ring labels); which labels are the K4
 occupants (Seeker 223: neither ring is identified as a whole K4 occupant); that the room tells products apart. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_carrier_identification_closed_on_record_152s_joint_the_shared_turn_is_one_sentence_both_members_knocked_once_is_the_reverse_the_least_and_not_derived

set_option autoImplicit false

namespace APFSib.JointSheetsRoom

open APFSib.JointSheets

theorem the_product_reading_takes_differences (C C' : JointM) :
    productReading (C - C') = productReading C - productReading C' := by
  ext <;> simp [productReading] <;> ring

/-- **1.** The two members' turns of any joint differ by a joint the product reads as nought. -/
theorem the_two_turns_of_a_joint_differ_by_a_joint_the_product_reads_as_nought (C : JointM) :
    productReading (knockFirst C - knockSecond C) = 0 := by
  rw [the_product_reading_takes_differences, (through_the_product_the_two_knocks_are_one_quarter_turn C).1,
    (through_the_product_the_two_knocks_are_one_quarter_turn C).2.1, sub_self]

/-- **2.** Every joint the product reads as nought is the two turns of one joint told apart. -/
theorem every_joint_the_product_reads_as_nought_is_the_two_turns_of_one_joint_told_apart (C : JointM)
    (h : productReading C = 0) : ∃ D : JointM, C = knockFirst D - knockSecond D := by
  obtain ⟨D, rfl⟩ := (the_product_reads_nothing_exactly_on_a_joint_beside_itself_both_knocked_once C).1 h
  refine ⟨knockSecond D, ?_⟩
  rw [(each_member_knocked_twice_is_the_reverse D).2, sub_neg_eq_add, add_comm]

/-- **3.** An additive reading gives the same value to the two members' turns of every joint exactly when it reads
the joint only through the product. -/
theorem a_reading_cannot_tell_which_member_turned_exactly_when_it_reads_only_the_product
    {G : Type*} [AddCommGroup G] (R : JointM →+ G) :
    (∀ C, R (knockFirst C) = R (knockSecond C)) ↔
      ∀ C C', productReading C = productReading C' → R C = R C' := by
  constructor
  · intro hR C C' h
    have h0 : productReading (C - C') = 0 := by
      rw [the_product_reading_takes_differences, h, sub_self]
    obtain ⟨D, hD⟩ := every_joint_the_product_reads_as_nought_is_the_two_turns_of_one_joint_told_apart _ h0
    have : R (C - C') = 0 := by
      rw [hD, map_sub, hR, sub_self]
    rw [map_sub, sub_eq_zero] at this
    exact this
  · intro h C
    apply h
    rw [(through_the_product_the_two_knocks_are_one_quarter_turn C).1,
      (through_the_product_the_two_knocks_are_one_quarter_turn C).2.1]

/-- **4.** An additive reading that cannot tell which member turned holds alike exactly the joints the product holds
alike when, and only when, it tells apart every two joints of different products. -/
theorem then_nothing_more_is_that_the_reading_tells_products_apart
    {G : Type*} [AddCommGroup G] (R : JointM →+ G) (hR : ∀ C, R (knockFirst C) = R (knockSecond C)) :
    (∀ C C', R C = R C' ↔ productReading C = productReading C') ↔
      ∀ C C', R C = R C' → productReading C = productReading C' := by
  constructor
  · intro h C C'
    exact (h C C').1
  · intro h C C'
    exact ⟨h C C', (a_reading_cannot_tell_which_member_turned_exactly_when_it_reads_only_the_product R).1 hR C C'⟩

/-- **5. Control.** The mark score of Seekers 222 and 223, the joint summed against the rows (1, -1) and (1, 1),
is an additive reading that tells the two turns of the pair of 1 + i apart: +2 against -2. -/
theorem the_mark_score_tells_which_member_turned :
    ∃ R : JointM →+ ℤ,
      R (knockFirst (pairM ⟨1, 1⟩ ⟨1, 1⟩)) = 2 ∧ R (knockSecond (pairM ⟨1, 1⟩ ⟨1, 1⟩)) = -2 := by
  refine ⟨AddMonoidHom.mk' (fun C => C 0 0 - C 0 1 + C 1 0 + C 1 1) (fun C C' => ?_), ?_, ?_⟩
  · simp only [Matrix.add_apply]
    ring
  · simp [knockFirst, pairM]
  · simp [knockSecond, pairM]

end APFSib.JointSheetsRoom
