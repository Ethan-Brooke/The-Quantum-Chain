/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_rules_own_ways_multiply_from_both_sides_three_turns_from_the_knocks_side_four_from_the_other_so_no_one_product_in_one_order_composes_them_and_one_turn_is_from_neither_alone
title: The rule's own ways multiply from both sides. One turn to the next axis is a product from both sides
 and from neither alone; three turns are a product from the knock's side alone and four from the other side
 alone; so no one product in one order composes them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 22:10 Pacific: "y", to this seat's Next line: to
 try to derive the fourth sentence of the page of 22:07, that the knock is a part of a way, by typing what
 following one unit way by another is. A direction; not a ruling. Claimed in MSG 165, 22:21.
 ON FILE, named and not repeated. This seat's files of 27 November and 3 December (APFSib.RoundsRing): six
 turns to the next axis are eight times the common knock, and a knock of both modulators reads as two rounds
 of the three axes. That is the fourth sentence in plain words, and it has been on file since 27 November.
 This seat's row 435: twice the turn is the product by one-less-the-unit from the near side and by the
 number of four ones from the far side (statement 2); a far-side product passes through the turn unchanged
 exactly when its last three parts are equal (statement 4); three turns bring a far-side number back
 (statement 5); a near-side product on the first two parts passes through (statement 7). The builder's
 three_turns_bring_each_heading_back_to_itself, November, of which the first half of statement 4 here is the
 product form, said again because statement 5 uses it. The builder's row 443, statements 2 and 7, from which
 the first clause of statement 6 follows. This seat's file of 22:07 (what a link must carry), whose
 statement 5 takes as its hypothesis that composing along a way is the grid's product in one order or the
 other.
 Searched for and not found on file: the turn's two parts fixed up to a plain number; the turn as a product
 from one side alone, refuted; two turns knocked once as a far-side product; four turns as a far-side
 product; that no one product in one order has three turns and four turns as its parts.
 No definition of following one unit way by another is made here. None is on file, and either order could
 be put into one by hand. The one following that is on file is a turn of the rule, so the question is asked
 of that.
status: PROVED. Arithmetic on the grid's numbers, the grid's product and the builder's turn. No definition is
 added.
statement: in words. The turn is the builder's turn to the next axis in the world of marks, in place.
 1. THE TURN'S TWO PARTS ARE FIXED UP TO A PLAIN WHOLE NUMBER. A number from the near side times the turn of
    every number is that number times a number from the far side exactly when the first is a plain whole
    number of one-and-the-unit and the second the same whole number of four ones.
 2. ONE TURN IS A PRODUCT FROM NEITHER SIDE ALONE.
 3. TWO TURNS, KNOCKED ONCE, ARE A PRODUCT FROM THE FAR SIDE ALONE. So what two turns do on the knock's side
    is one knock back.
 4. THREE TURNS ARE A PRODUCT FROM THE NEAR SIDE ALONE, by one-and-the-unit doubled; FOUR TURNS ARE A PRODUCT
    FROM THE FAR SIDE ALONE, by the number of four ones doubled.
 5. NO ONE PRODUCT IN ONE ORDER COMPOSES THEM. Where composing along a way is the grid's product in one
    order or the other, three turns are following by one fixed part exactly in the near order, and four
    turns exactly in the far order. So not both.
 6. A PRODUCT FROM BOTH SIDES, WITH ITS NEAR NUMBER ON THE FIRST HEADING, goes with the knock; knocked once
    more at its far end it is the same with its near number knocked; and two in a row are one, the near
    numbers multiplied and the far numbers multiplied in order.
note: What it shows. The hypothesis of statement 5 of the file of 22:07 is not met by the rule's own ways:
 they multiply from both sides. So the fork of that page, links on the knock's side or on the other, is not
 the whole of what a part of a way can be. A part of a way on file holds a number on each side: on the
 knock's side a number on the first heading, on the other side any number. The knock sits on the first of
 these (statement 3, and the six turns on file).
 WHAT IT DOES NOT SHOW. That a link is a part of a way as a turn is. Which side the number of the ways a link
 carries (call 28) multiplies from. That this holds of the rule laid on the six headings as it holds of the
 world of marks in place: there one round in place is eight times the number, plain (row 440), because the
 laying takes the near part back out each round. That any premise follows from the inputs. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.WaysMultiplyFromBothSides

open APFPaper6.TurnRule3 APFPaper6.MarkWorld

/-- **1. The turn's two parts are fixed up to a plain whole number.** -/
theorem the_two_parts_of_the_turn_to_the_next_axis_are_fixed_up_to_a_plain_whole_number
    (a b : Num4) :
    (∀ q : Num4, qmul a (relay q) = qmul q b) ↔
      ∃ t : ℤ, a = ⟨t, t, 0, 0⟩ ∧ b = ⟨t, t, t, t⟩ := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h ⟨1, 0, 0, 0⟩
    have h2 := h ⟨0, 1, 0, 0⟩
    have h3 := h ⟨0, 0, 1, 0⟩
    simp only [relay, qmul, Num4.mk.injEq] at h1 h2 h3
    refine ⟨a0, ?_, ?_⟩
    · have e1 : a1 = a0 := by omega
      have e2 : a2 = 0 := by omega
      have e3 : a3 = 0 := by omega
      rw [e1, e2, e3]
    · have e0 : b0 = a0 := by omega
      have e1 : b1 = a0 := by omega
      have e2 : b2 = a0 := by omega
      have e3 : b3 = a0 := by omega
      rw [e0, e1, e2, e3]
  · rintro ⟨t, ha, hb⟩
    simp only [Num4.mk.injEq] at ha hb
    obtain ⟨h0, h1, h2, h3⟩ := ha
    obtain ⟨k0, k1, k2, k3⟩ := hb
    intro q
    ext <;> simp only [relay, qmul, h0, h1, h2, h3, k0, k1, k2, k3] <;> ring

/-- **2. One turn is a product from neither side alone.** -/
theorem one_turn_to_the_next_axis_is_a_product_from_neither_side_alone :
    (¬ ∃ κ : Num4, ∀ q : Num4, relay q = qmul κ q) ∧
      ¬ ∃ κ : Num4, ∀ q : Num4, relay q = qmul q κ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    have h1 := h ⟨1, 0, 0, 0⟩
    have h2 := h ⟨0, 1, 0, 0⟩
    simp only [relay, qmul, Num4.mk.injEq] at h1 h2
    omega
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    have h1 := h ⟨1, 0, 0, 0⟩
    have h2 := h ⟨0, 0, 1, 0⟩
    simp only [relay, qmul, Num4.mk.injEq] at h1 h2
    omega

/-- **3. Two turns, knocked once, are a product from the far side alone.** -/
theorem two_turns_to_the_next_axis_knocked_once_are_a_product_from_the_far_side_alone (q : Num4) :
    turnInPlace ⟨0, 1, 0, 0⟩ (relay (relay q)) = qmul q ⟨-1, 1, 1, 1⟩ := by
  ext <;> simp only [turnInPlace, relay, qmul] <;> ring

/-- **4. Three turns are a product from the near side alone, by one-and-the-unit doubled; four turns are a
product from the far side alone, by the number of four ones doubled.** -/
theorem three_turns_are_a_product_from_the_near_side_alone_and_four_turns_a_product_from_the_far_side_alone
    (q : Num4) :
    relay (relay (relay q)) = qmul ⟨2, 2, 0, 0⟩ q ∧
      relay (relay (relay (relay q))) = qmul q ⟨2, 2, 2, 2⟩ := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp only [relay, qmul] <;> ring

/-- **5. No one product in one order composes them.** Where composing along a way is the grid's product in
one order or the other, three turns are following by one fixed part exactly in the near order, and four
turns exactly in the far order. So not both. -/
theorem where_composing_is_the_grids_product_in_one_order_three_turns_are_a_part_only_in_the_near_order_and_four_turns_only_in_the_far_order_so_not_both
    (c : Num4 → Num4 → Num4)
    (hc : (∀ x u : Num4, c x u = qmul u x) ∨ (∀ x u : Num4, c x u = qmul x u)) :
    ((∃ κ : Num4, ∀ x : Num4, relay (relay (relay x)) = c x κ) ↔
        ∀ x u : Num4, c x u = qmul u x) ∧
      ((∃ κ : Num4, ∀ x : Num4, relay (relay (relay (relay x))) = c x κ) ↔
        ∀ x u : Num4, c x u = qmul x u) ∧
      ¬ ((∃ κ : Num4, ∀ x : Num4, relay (relay (relay x)) = c x κ) ∧
          ∃ κ : Num4, ∀ x : Num4, relay (relay (relay (relay x))) = c x κ) := by
  rcases hc with hn | hf
  · have notfar : ¬ ∀ x u : Num4, c x u = qmul x u := by
      intro h
      have e := congrArg Num4.z (h ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩)
      rw [hn] at e
      simp only [qmul] at e
      omega
    have no4 : ¬ ∃ κ : Num4, ∀ x : Num4, relay (relay (relay (relay x))) = c x κ := by
      rintro ⟨⟨a, b, c', d⟩, h⟩
      have h1 := h ⟨1, 0, 0, 0⟩
      have h2 := h ⟨0, 1, 0, 0⟩
      rw [hn] at h1 h2
      simp only [relay, qmul, Num4.mk.injEq] at h1 h2
      omega
    refine ⟨⟨fun _ => hn, fun _ => ⟨⟨2, 2, 0, 0⟩, fun x => ?_⟩⟩,
      ⟨fun h => absurd h no4, fun h => absurd h notfar⟩, fun h => no4 h.2⟩
    rw [hn]
    exact (three_turns_are_a_product_from_the_near_side_alone_and_four_turns_a_product_from_the_far_side_alone
      x).1
  · have notnear : ¬ ∀ x u : Num4, c x u = qmul u x := by
      intro h
      have e := congrArg Num4.z (h ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩)
      rw [hf] at e
      simp only [qmul] at e
      omega
    have no3 : ¬ ∃ κ : Num4, ∀ x : Num4, relay (relay (relay x)) = c x κ := by
      rintro ⟨⟨a, b, c', d⟩, h⟩
      have h1 := h ⟨1, 0, 0, 0⟩
      have h2 := h ⟨0, 0, 1, 0⟩
      rw [hf] at h1 h2
      simp only [relay, qmul, Num4.mk.injEq] at h1 h2
      omega
    refine ⟨⟨fun h => absurd h no3, fun h => absurd h notnear⟩,
      ⟨fun _ => hf, fun _ => ⟨⟨2, 2, 2, 2⟩, fun x => ?_⟩⟩, fun h => no3 h.1⟩
    rw [hf]
    exact (three_turns_are_a_product_from_the_near_side_alone_and_four_turns_a_product_from_the_far_side_alone
      x).2

/-- **6. A product from both sides, with its near number on the first heading,** goes with the knock; knocked
once more at its far end it is the same with its near number knocked; and two in a row are one, the near
numbers multiplied and the far numbers multiplied in order. -/
theorem a_product_from_both_sides_with_its_near_number_on_the_first_heading_goes_with_the_knock_takes_a_knock_into_its_near_number_and_two_in_a_row_are_one
    (s t s' t' : ℤ) (b b' x : Num4) :
    qmul (qmul ⟨s, t, 0, 0⟩ (turnInPlace ⟨0, 1, 0, 0⟩ x)) b =
        turnInPlace ⟨0, 1, 0, 0⟩ (qmul (qmul ⟨s, t, 0, 0⟩ x) b) ∧
      turnInPlace ⟨0, 1, 0, 0⟩ (qmul (qmul ⟨s, t, 0, 0⟩ x) b) = qmul (qmul ⟨-t, s, 0, 0⟩ x) b ∧
      qmul (qmul ⟨s', t', 0, 0⟩ (qmul (qmul ⟨s, t, 0, 0⟩ x) b)) b' =
        qmul (qmul ⟨s' * s - t' * t, s' * t + t' * s, 0, 0⟩ x) (qmul b b') := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp only [turnInPlace, qmul] <;> ring

end APFSib.WaysMultiplyFromBothSides
