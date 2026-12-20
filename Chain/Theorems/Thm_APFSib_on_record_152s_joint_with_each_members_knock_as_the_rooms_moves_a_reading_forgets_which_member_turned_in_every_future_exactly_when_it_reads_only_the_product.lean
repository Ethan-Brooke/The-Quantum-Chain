/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_record_152s_joint_with_each_members_knock_as_the_rooms_moves_a_reading_forgets_which_member_turned_in_every_future_exactly_when_it_reads_only_the_product
title: On record 152's joint, with each member's knock as the room's moves, a reading forgets which member turned in
 every future exactly when it reads only the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:40 (see the definitions file). P10, the 00:55 ruling ("two things at a place,
 one shared turn"). Sib 555 (row 2318): an additive reading gives the two turns of every joint one value exactly when
 it reads only the product. Sib 556 (row 2319): R1 to R3. Sib 557: on the room's typed field R2 holds by its type;
 off it the rings remember. Auditor 223: the next test is a receiver that keeps only the joint data.
status: theorems on supplied definitions (Sib 546's joint, its two knocks, its two readings).
statement: in words. The room's moves are the two members' knocks; futures are SameFuture under a reading.
 1. (the_product_moves_with_the_moves) Either knock turns the product a quarter turn.
 2. (two_joints_have_one_future_through_the_product_exactly_when_they_have_one_product) Under the product reading the
    causal states are the products: a receiver that keeps only the product.
 3. (through_the_product_the_two_turns_share_every_future) The first member turned and the second member turned have
    one future.
 4. (a_reading_forgets_which_member_turned_in_every_future_exactly_when_it_reads_only_the_product) For any additive
    reading: the two turns of every joint have one future exactly when the reading reads only the product. The
    static condition of Sib 555 settles the dynamic one, because both knocks move the product alike.
 5. (through_the_second_sheet_the_two_turns_share_a_future_only_where_it_reads_nought) Under the conjugate reading the
    two turns of a joint have one future exactly when its conjugate reading is nought: a receiver that keeps the
    second sheet remembers which member turned.
note: What it shows: on record 152's joint, R2 as a statement about futures is exactly "the receiver keeps only the
 product". A receiver that keeps only the joint's product (Auditor 223's next test) forgets which member turned in
 every future; one that keeps the second sheet does not. What it does not show: which sheet the original served
 receiver pays for (the Seeker's 224: two served histories with the same paid futures hold products 32 and 32i, so
 the paid futures there do not even hold the product's phase); R1 or R3; any count change. P10 stays counted. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRoomsTwoMovesOnRecord152sJointEachMembersKnock
import Theorems.Thm_APFSib_a_reading_of_record_152s_joint_that_cannot_tell_which_member_turned_reads_it_only_through_the_product_so_the_shared_turn_is_a_room_that_forgets_which

set_option autoImplicit false

namespace APFSib.JointFutures

open APFSib.JointSheets APFSib.JointSheetsRoom APFSib.Predictor

/-- 1. Either knock turns the product a quarter turn. -/
theorem the_product_moves_with_the_moves (m : Bool) (C : JointM) :
    productReading (roomMove m C) = ⟨0, 1⟩ * productReading C := by
  cases m
  · exact (through_the_product_the_two_knocks_are_one_quarter_turn C).1
  · exact (through_the_product_the_two_knocks_are_one_quarter_turn C).2.1

theorem the_product_after_a_word (w : List Bool) (C : JointM) :
    productReading (run roomMove w C) = (⟨0, 1⟩ : GaussianInt) ^ w.length * productReading C := by
  induction w generalizing C with
  | nil => simp [run]
  | cons m w ih =>
    simp only [run, List.length_cons]
    rw [ih, the_product_moves_with_the_moves, pow_succ]
    ring

/-- 2. Under the product reading two joints have one future exactly when they have one product. -/
theorem two_joints_have_one_future_through_the_product_exactly_when_they_have_one_product (C C' : JointM) :
    SameFuture roomMove productReading C C' ↔ productReading C = productReading C' := by
  constructor
  · intro h; exact h []
  · intro h w
    rw [the_product_after_a_word, the_product_after_a_word, h]

/-- 3. Through the product the two turns share every future. -/
theorem through_the_product_the_two_turns_share_every_future (C : JointM) :
    SameFuture roomMove productReading (knockFirst C) (knockSecond C) := by
  rw [two_joints_have_one_future_through_the_product_exactly_when_they_have_one_product]
  exact (the_product_moves_with_the_moves false C).trans (the_product_moves_with_the_moves true C).symm

/-- 4. For any additive reading, the two turns of every joint have one future exactly when it reads only the
product. -/
theorem a_reading_forgets_which_member_turned_in_every_future_exactly_when_it_reads_only_the_product
    {G : Type} [AddCommGroup G] (R : JointM →+ G) :
    (∀ C, SameFuture roomMove (⇑R) (knockFirst C) (knockSecond C)) ↔
      ∀ C C', productReading C = productReading C' → R C = R C' := by
  constructor
  · intro h
    exact (a_reading_cannot_tell_which_member_turned_exactly_when_it_reads_only_the_product R).1 (fun C => h C [])
  · intro hR C w
    apply hR
    exact (through_the_product_the_two_turns_share_every_future C) w

theorem the_second_sheet_stays_nought (m : Bool) (C : JointM) (h : conjReading C = 0) :
    conjReading (roomMove m C) = 0 := by
  cases m
  · rw [show roomMove false C = knockFirst C from rfl,
      (through_the_conjugate_product_the_two_knocks_are_opposite_quarter_turns C).1, h, mul_zero]
  · rw [show roomMove true C = knockSecond C from rfl,
      (through_the_conjugate_product_the_two_knocks_are_opposite_quarter_turns C).2.1, h, mul_zero, neg_zero]

theorem the_second_sheet_stays_nought_after_a_word (w : List Bool) (C : JointM) (h : conjReading C = 0) :
    conjReading (run roomMove w C) = 0 := by
  induction w generalizing C with
  | nil => exact h
  | cons m w ih => exact ih _ (the_second_sheet_stays_nought m C h)

/-- 5. Through the second sheet the two turns share a future only where it reads nought. -/
theorem through_the_second_sheet_the_two_turns_share_a_future_only_where_it_reads_nought (C : JointM) :
    SameFuture roomMove conjReading (knockFirst C) (knockSecond C) ↔ conjReading C = 0 := by
  have h1 := (through_the_conjugate_product_the_two_knocks_are_opposite_quarter_turns C).1
  have h2 := (through_the_conjugate_product_the_two_knocks_are_opposite_quarter_turns C).2.1
  constructor
  · intro h
    have e : conjReading (knockFirst C) = conjReading (knockSecond C) := h []
    rw [h1, h2] at e
    have e2 : (2 : GaussianInt) * (⟨0, 1⟩ * conjReading C) = 0 := by rw [two_mul]; nth_rewrite 2 [e]; simp
    have hne : (2 : GaussianInt) * ⟨0, 1⟩ ≠ 0 := by decide
    rw [← mul_assoc] at e2
    exact (mul_eq_zero.1 e2).resolve_left hne
  · intro h w
    have a : conjReading (knockFirst C) = 0 := by rw [h1, h, mul_zero]
    have b : conjReading (knockSecond C) = 0 := by rw [h2, h, mul_zero, neg_zero]
    rw [the_second_sheet_stays_nought_after_a_word w _ a, the_second_sheet_stays_nought_after_a_word w _ b]

end APFSib.JointFutures
