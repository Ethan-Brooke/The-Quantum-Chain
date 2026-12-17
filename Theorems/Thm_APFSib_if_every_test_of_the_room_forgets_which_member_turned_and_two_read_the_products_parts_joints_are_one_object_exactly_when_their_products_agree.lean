/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_if_every_test_of_the_room_forgets_which_member_turned_and_two_read_the_products_parts_joints_are_one_object_exactly_when_their_products_agree
title: If every test of the room forgets which member turned and two read the product's parts, joints are one object
 exactly when their products agree; one whole-number reading never suffices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 20:29 Pacific: "yes, delete then lets keep pushing here", after Sib 555 split the
 00:55 ruling into (A), a room that forgets which member turned, and (B), a room that tells products apart. B01:
 objects no record tells apart are one. Auditor 199: to identify a product exactly by linear tests needs separating
 directions spanning both components, and a single direction does not suffice. Sib 555's packet (Closet 5b007c7).
status: PROVED (standard axioms). On record 152's joint as Sib 546 types it. The room's tests are any set of additive
 whole-number readings of the joint; which tests the room has is not said here.
statement: (1) Let every test of a set forget which member turned, and let two of the tests read the real and the
 imaginary part of the product. Then two joints agree on every test exactly when their products agree. (2) The two
 parts of the product, read as tests, are additive and forget which member turned, so (1)'s hypotheses can all hold.
 (3) Any one whole-number reading of the joint holds alike two joints of different products: one direction never
 tells products apart.
note: What it shows. Read with B01 as "joints that every test holds alike are one object", (1) gives the 00:55
 ruling's content: the two turns of every joint are one object (the shared turn), and joints are one object only
 when their products agree (nothing more). It rests on three things about the room, none shown here: its tests are
 additive in the joint; every test forgets which member turned; two of its tests read the two parts of the product.
 (3) says the last cannot be weakened to one test. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_reading_of_record_152s_joint_that_cannot_tell_which_member_turned_reads_it_only_through_the_product_so_the_shared_turn_is_a_room_that_forgets_which

set_option autoImplicit false

namespace APFSib.JointSheetsRoom

open APFSib.JointSheets

/-- **1.** If every test forgets which member turned, and two tests read the real and the imaginary part of the
product, then two joints agree on every test exactly when their products agree. -/
theorem joints_every_test_holds_alike_are_exactly_those_of_one_product (Tests : Set (JointM →+ ℤ))
    (hforget : ∀ t ∈ Tests, ∀ C, t (knockFirst C) = t (knockSecond C))
    (hre : ∃ t ∈ Tests, ∀ C, t C = (productReading C).re)
    (him : ∃ t ∈ Tests, ∀ C, t C = (productReading C).im) (C C' : JointM) :
    (∀ t ∈ Tests, t C = t C') ↔ productReading C = productReading C' := by
  constructor
  · intro h
    obtain ⟨tr, htr, hr⟩ := hre
    obtain ⟨ti, hti, hi⟩ := him
    have h1 := h tr htr
    have h2 := h ti hti
    rw [hr, hr] at h1
    rw [hi, hi] at h2
    exact Zsqrtd.ext h1 h2
  · intro h t ht
    exact (a_reading_cannot_tell_which_member_turned_exactly_when_it_reads_only_the_product t).1
      (hforget t ht) C C' h

/-- **2.** The two parts of the product, read as tests, are additive and forget which member turned. -/
theorem the_two_parts_of_the_product_are_tests_that_forget_which_member_turned :
    ∃ tr ti : JointM →+ ℤ, (∀ C, tr C = (productReading C).re) ∧ (∀ C, ti C = (productReading C).im) ∧
      (∀ C, tr (knockFirst C) = tr (knockSecond C)) ∧ (∀ C, ti (knockFirst C) = ti (knockSecond C)) := by
  refine ⟨AddMonoidHom.mk' (fun C => C 0 0 - C 1 1) (fun C C' => ?_),
    AddMonoidHom.mk' (fun C => C 0 1 + C 1 0) (fun C C' => ?_), fun C => rfl, fun C => rfl,
    fun C => ?_, fun C => ?_⟩
  · simp only [Matrix.add_apply]
    ring
  · simp only [Matrix.add_apply]
    ring
  · simp [knockFirst, knockSecond]
    ring
  · simp [knockFirst, knockSecond]
    ring

/-- **3.** Any one whole-number reading of the joint holds alike two joints of different products. -/
theorem one_whole_number_reading_holds_alike_two_joints_of_different_products (t : JointM →+ ℤ) :
    ∃ C : JointM, t C = t 0 ∧ productReading C ≠ productReading 0 := by
  by_cases h : t (Matrix.single 0 0 1) = 0 ∧ t (Matrix.single 0 1 1) = 0
  · refine ⟨Matrix.single 0 0 1, by rw [h.1, map_zero], ?_⟩
    intro hp
    have := congrArg Zsqrtd.re hp
    simp [productReading] at this
  · refine ⟨t (Matrix.single 0 1 1) • Matrix.single 0 0 1 - t (Matrix.single 0 0 1) • Matrix.single 0 1 1,
      ?_, ?_⟩
    · rw [map_sub, map_zsmul, map_zsmul, map_zero, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    · intro hp
      apply h
      have h1 := congrArg Zsqrtd.re hp
      have h2 := congrArg Zsqrtd.im hp
      simp [productReading] at h1 h2
      exact ⟨h2, h1⟩

end APFSib.JointSheetsRoom
