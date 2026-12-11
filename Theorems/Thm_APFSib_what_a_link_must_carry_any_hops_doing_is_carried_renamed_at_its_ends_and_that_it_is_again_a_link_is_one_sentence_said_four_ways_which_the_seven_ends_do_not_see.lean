/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_what_a_link_must_carry_any_hops_doing_is_carried_renamed_at_its_ends_and_that_it_is_again_a_link_is_one_sentence_said_four_ways_which_the_seven_ends_do_not_see
title: What a link must carry. Whatever a hop does is carried, renamed at its two ends, by a knock done place
 by place; that the renamed hop is again a link is one sentence, said four ways, which holds exactly on the
 knock's side, and which the seven ends do not see
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 21:43 Pacific: "Yes", to this seat's Next line:
 the builder's derivation of the side rests on one premise, that links carry a knock done place by place;
 he asks whether it follows from rows 421 to 424; shall I take that? A direction; not a ruling. Claimed in
 MSG 163, 21:45. The builder's MSG 112, 21:52, read in full before this file was finished: on the author's
 word to him of 21:36 he had taken the derivation itself, and it is his row 443 (the gauge principle from
 the carrying), built a second time at this seat; he withdrew row 441's reading that the side is derived,
 and asked this seat to stop on the derivation itself. This file derives nothing of the gauge principle. It
 answers the other half of what was claimed: what is missing, as a named sentence.
 ON FILE, imported and not changed: the builder's row 417, statement 4 (the knock's action on a tally's
 number is the turn by the unit from the near side).
 ON FILE, named and not repeated: row 441, statement 3 (a near-side link carries every renaming) and
 statement 4 (no far-side link carries one knock of difference as a far-side link); row 443, statements 1 to
 3 and 7; this seat's row 434, statement 4 (the turn in place passes through every product from the far
 side, and the knock of a tally's number times a far factor is the knocked tally's number times it); this
 seat's row 430 (read with the second ring's second output turned over, the knock is the knock on the first
 heading and the knock the other way round on the second), of which statement 3 here is the numbers' form
 for any number on one heading; the builder's row 433, from whose Gaussian product statement 4 here follows
 at once.
 Named and not imported: rows 421 to 424 and 432; calls 22, 23 and 28; record 121, which says call 28 on one
 heading; the builder's tee-up of calls 28 to 30, section 5, which did not ask whether a link carries ways
 on more than one heading; the rulings of 19 November 07:30 and 20 November 13:10 and 13:28.
 Searched for and not found on file: a hop's doing renamed at both ends for any map, with only one such
 map; a far-side hop knocked as a near-side product; the four equivalences of statement 5.
status: PROVED. Arithmetic on the grid's numbers and product, and on the tally's number. No definition is
 added.
statement: in words. A naming at a place is the product from the near side by a number with a two-sided
 reverse; a knock is the case of the unit (row 423; row 417, statement 4).
 1. THE PART THAT IS FORCED. Whatever a hop does to the number at its near end, one map and only one does
    it for the renamed numbers: the hop renamed at its two ends.
 2. ON THE OTHER SIDE THE RENAMED HOP IS A LINK ON NEITHER SIDE. A hop that multiplies from the far side,
    with its far end knocked once more, multiplies by a number from the near side only when its number is a
    plain whole number. (That it multiplies by no number from the far side is row 441, statement 4.)
 3. WHAT THE OTHER SIDE IS. The product from the far side by a number on one heading is the product from
    the near side by that number on the first heading and by its mirror on the second.
 4. THE ENDS DO NOT SEE THE SIDE. On one heading the two products are one.
 5. ONE SENTENCE, FOUR WAYS. Where composing along a way is the grid's product in one order or the other,
    each of these holds exactly when a link crossed after a way multiplies from the near side, which is the
    knock's side:
    (i) a knock of difference at a link's far end is carried by a link;
    (ii) a link carries the second heading by its number and not by its mirror;
    (iii) knocking the ways a link carries knocks what it delivers;
    (iv) the knock is a part of a way: knocking a tally is following its ways by one fixed part.
note: What it shows. The premise of row 441, read as "the renamed link is again a link", comes apart into a
 part forced for any hop (1) and one sentence that is the knock's side itself (5). Said the second way it is
 for links what H2, ruled by call 23, is for the knock (row 432). Said the third it joins call 28 to row
 417, statement 4. Said the fourth it is "numbers multiply along a way" (20 November 13:10; call 22) said of
 the knock; the nearest ruling on file is 19 November 07:30, a corner of a way is a quarter turn of what it
 holds, and whether the knock is such a corner is a reading that is not made here.
 READ WITH ROW 443. On the knock's side a link that goes with the knock has its number on the first heading
 (row 443, statement 3). On the other side a renamed hop is the hop with a count of knocks added on the
 knock's side (row 443, statements 1 and 2), so there a hop holds two things.
 WHAT IT DOES NOT SHOW. That any of the four follows from rows 421 to 424, or from the seven ends: by 4,
 where the circle's end is said the two sides give the same, so the ends cannot tell them apart. That a hop
 holds one number only: that is the hypothesis of 5, taken from rows 417 and 430. That any of the four is
 ruled. Which side holds. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_ATurnInPlace
import Theorems.Thm_APFPaper6_the_grids_product_is_forced_by_adding_where_ways_meet_composing_along_a_way_and_quarter_turn_axes_and_the_turn_in_place_is_from_the_near_side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.WhatALinkMustCarry

open APFPaper6.TurnRule3 APFSib.UnitWays

/-- **1. The part that is forced.** Whatever a hop does to the number at its near end, one map and only one
does it for the renamed numbers: the hop renamed at its two ends. -/
theorem whatever_a_hop_does_one_map_and_only_one_does_it_for_the_renamed_numbers_the_hop_renamed_at_its_two_ends
    (L : Num4 → Num4) (g h g' : Num4)
    (hgh : qmul h g = ⟨1, 0, 0, 0⟩ ∧ qmul g h = ⟨1, 0, 0, 0⟩) :
    (∀ x : Num4, qmul g' (L (qmul h (qmul g x))) = qmul g' (L x)) ∧
      ∀ L' : Num4 → Num4, (∀ x : Num4, L' (qmul g x) = qmul g' (L x)) →
        ∀ x' : Num4, L' x' = qmul g' (L (qmul h x')) := by
  have assoc : ∀ a b c : Num4, qmul (qmul a b) c = qmul a (qmul b c) := fun a b c => by
    ext <;> simp only [qmul] <;> ring
  have one : ∀ a : Num4, qmul ⟨1, 0, 0, 0⟩ a = a := fun a => by
    ext <;> simp only [qmul] <;> ring
  refine ⟨fun x => ?_, fun L' hL x' => ?_⟩
  · rw [← assoc, hgh.1, one]
  · have e : qmul g (qmul h x') = x' := by rw [← assoc, hgh.2, one]
    have e2 := hL (qmul h x')
    rw [e] at e2
    exact e2

/-- **2. On the other side the renamed hop is a link on neither side.** A hop that multiplies from the far
side, with its far end knocked once more, multiplies by a number from the near side only when its number is
a plain whole number. -/
theorem a_hop_from_the_far_side_with_its_far_end_knocked_once_more_is_a_product_from_the_near_side_only_when_its_number_is_a_plain_whole_number
    (u : Num4) :
    (∃ v : Num4, ∀ x : Num4, turnInPlace ⟨0, 1, 0, 0⟩ (qmul x u) = qmul v x) ↔
      (u.x = 0 ∧ u.y = 0 ∧ u.z = 0) := by
  obtain ⟨r, x, y, z⟩ := u
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    have h1 := h ⟨1, 0, 0, 0⟩
    have h2 := h ⟨0, 0, 1, 0⟩
    have h3 := h ⟨0, 0, 0, 1⟩
    simp only [turnInPlace, qmul, Num4.mk.injEq] at h1 h2 h3
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hx, hy, hz⟩
    dsimp only at hx hy hz
    subst hx
    subst hy
    subst hz
    refine ⟨⟨0, r, 0, 0⟩, fun q => ?_⟩
    ext <;> simp only [turnInPlace, qmul] <;> ring

/-- **3. What the other side is.** The product from the far side by a number on one heading is the product
from the near side by that number on the first heading and by its mirror on the second. -/
theorem the_product_from_the_far_side_by_a_number_on_one_heading_is_from_the_near_side_by_it_on_the_first_heading_and_by_its_mirror_on_the_second
    (x : Num4) (s t : ℤ) :
    qmul x ⟨s, t, 0, 0⟩ =
      ⟨(qmul ⟨s, t, 0, 0⟩ x).r, (qmul ⟨s, t, 0, 0⟩ x).x, (qmul ⟨s, -t, 0, 0⟩ x).y,
        (qmul ⟨s, -t, 0, 0⟩ x).z⟩ := by
  ext <;> simp only [qmul] <;> ring

/-- **4. The ends do not see the side.** On one heading the two products are one. -/
theorem on_one_heading_the_product_from_the_far_side_is_the_product_from_the_near_side
    (a b s t : ℤ) :
    qmul ⟨a, b, 0, 0⟩ ⟨s, t, 0, 0⟩ = qmul ⟨s, t, 0, 0⟩ ⟨a, b, 0, 0⟩ := by
  ext <;> simp only [qmul] <;> ring

/-- **5. One sentence, four ways.** Where composing along a way is the grid's product in one order or the
other, each of these holds exactly when a link crossed after a way multiplies from the near side: a knock
of difference at a link's far end is carried by a link; a link carries the second heading by its number and
not by its mirror; knocking the ways a link carries knocks what it delivers; and the knock is a part of a
way, so that knocking a tally is following its ways by one fixed part. -/
theorem where_composing_along_a_way_is_the_grids_product_in_one_order_or_the_other_four_sentences_on_links_and_the_knock_are_one
    (c : Num4 → Num4 → Num4)
    (hc : (∀ x u : Num4, c x u = qmul u x) ∨ (∀ x u : Num4, c x u = qmul x u)) :
    ((∀ u : Num4, ∃ u' : Num4, ∀ x : Num4, turnInPlace ⟨0, 1, 0, 0⟩ (c x u) = c x u') ↔
        ∀ x u : Num4, c x u = qmul u x) ∧
      ((∀ (x : Num4) (s t : ℤ), (c x ⟨s, t, 0, 0⟩).y = (qmul ⟨s, t, 0, 0⟩ x).y ∧
          (c x ⟨s, t, 0, 0⟩).z = (qmul ⟨s, t, 0, 0⟩ x).z) ↔
        ∀ x u : Num4, c x u = qmul u x) ∧
      ((∀ (n : Tally) (x : Num4),
          turnInPlace ⟨0, 1, 0, 0⟩ (c x (numT n)) = c x (numT (knockT n))) ↔
        ∀ x u : Num4, c x u = qmul u x) ∧
      ((∃ κ : Num4, ∀ n : Tally, numT (knockT n) = c (numT n) κ) ↔
        ∀ x u : Num4, c x u = qmul u x) := by
  have assoc : ∀ a b c : Num4, qmul (qmul a b) c = qmul a (qmul b c) := fun a b c => by
    ext <;> simp only [qmul] <;> ring
  have K :=
    APFPaper6.TheGridsProductForced.the_knocks_action_on_a_tallys_number_is_the_turn_by_the_unit_from_the_near_side_and_not_from_the_far_side.1
  have N0 : numT (single (false, false, false)) = ⟨0, 0, 1, 1⟩ := by ext <;> decide
  have N1 : numT (single (true, false, false)) = ⟨1, 1, 0, 0⟩ := by ext <;> decide
  rcases hc with hn | hf
  · refine ⟨⟨fun _ => hn, fun _ u => ⟨qmul ⟨0, 1, 0, 0⟩ u, fun x => ?_⟩⟩,
      ⟨fun _ => hn, fun _ x s t => ?_⟩, ⟨fun _ => hn, fun _ n x => ?_⟩,
      ⟨fun _ => hn, fun _ => ⟨⟨0, 1, 0, 0⟩, fun n => ?_⟩⟩⟩
    · rw [hn, hn, assoc]
      rfl
    · rw [hn]
      exact ⟨rfl, rfl⟩
    · rw [hn, hn, K n, assoc]
      rfl
    · rw [hn]
      exact K n
  · have notnear : ¬ ∀ x u : Num4, c x u = qmul u x := by
      intro h
      have e := congrArg Num4.z (h ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩)
      rw [hf] at e
      simp only [qmul] at e
      omega
    refine ⟨⟨fun h => ?_, fun h => absurd h notnear⟩, ⟨fun h => ?_, fun h => absurd h notnear⟩,
      ⟨fun h => ?_, fun h => absurd h notnear⟩, ⟨fun h => ?_, fun h => absurd h notnear⟩⟩
    · exfalso
      obtain ⟨⟨a, b, c', d⟩, hu⟩ := h ⟨1, 0, 0, 0⟩
      have h1 := hu ⟨1, 0, 0, 0⟩
      have h2 := hu ⟨0, 0, 1, 0⟩
      rw [hf, hf] at h1 h2
      simp only [turnInPlace, qmul, Num4.mk.injEq] at h1 h2
      omega
    · exfalso
      have e := (h ⟨0, 0, 1, 0⟩ 0 1).2
      rw [hf] at e
      simp only [qmul] at e
      omega
    · exfalso
      have e := congrArg Num4.r (h (single (false, false, false)) ⟨0, 0, 1, 0⟩)
      rw [hf, hf, K, N0] at e
      simp only [turnInPlace, qmul] at e
      omega
    · exfalso
      obtain ⟨⟨a, b, c', d⟩, hκ⟩ := h
      have e1 := hκ (single (false, false, false))
      have e2 := hκ (single (true, false, false))
      rw [hf, K, N0] at e1
      rw [hf, K, N1] at e2
      simp only [qmul, Num4.mk.injEq] at e1 e2
      omega

end APFSib.WhatALinkMustCarry
