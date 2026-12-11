/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_another_reading_of_a_place_is_a_turn_of_the_mark_space
title: Another reading of the two-part number of a place moves the K layer's mark direction by a turn of the mark space: the next axis by a third of a turn with the length doubled, the headings exchanged by a half turn, the sign on one heading by a half turn; the reverse moves nothing; and the mirror image reverses every direction, which is not a turn
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APFPaper6_OtherReadingsOfAPlace. This seat's
 Thm_APFPaper6_a_place_is_a_two_component_carrier (pass 81) for the reading and for
 the_direction_of_a_long_wave_is_the_mark_direction.
status: PROVED of the readings named. "Another choice" means the three changes named and whatever is
 made of them one after another; no claim is made of a reading not built from these. No declared input
 is consumed.
consumes_inputs: none.
statement:
 - (reading_along_the_next_axis_is_a_third_of_a_turn_of_the_mark_space) the mark direction of the number
   read along the next axis is twice the third turn of the mark direction.
 - (exchanging_the_two_headings_is_a_half_turn_of_the_mark_space,
   changing_the_sign_on_one_heading_is_a_half_turn_of_the_mark_space,
   the_reverse_moves_no_direction) the other changes of reading.
 - (the_mirror_image_reverses_every_direction) the mirror image of pass 87.
 - (the_changes_of_reading_are_turns_of_the_mark_space, a_turn_after_a_turn_is_a_turn,
   doing_nothing_is_a_turn, three_third_turns_are_doing_nothing) the three moves are turns, and turns
   one after another are a turn.
 - (the_reverse_of_every_direction_keeps_the_product_and_turns_the_cross_product_over,
   the_reverse_of_every_direction_is_not_a_turn) the mirror image's move is not a turn.
 - (the_mark_direction_read_along_each_mark) the mark direction read along the second and third marks.
not claimed: that these are all the readings; that the K layer's mark space is space; anything about
 how often. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_OtherReadingsOfAPlace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper5.K3

namespace APFPaper6.MarkWorld

/-- Read along the next axis, the mark direction is turned a third of a turn, and its length doubled. -/
theorem reading_along_the_next_axis_is_a_third_of_a_turn_of_the_mark_space (q : Num4) :
    markDirection (heldOfNum (relay q)) = smul3 2 (thirdTurn (markDirection (heldOfNum q))) := by
  ext <;>
    simp only [markDirection, heldOfNum, heldOf, relay, smul3, thirdTurn, crossRe, crossIm, recA,
      recB] <;> push_cast <;> ring

theorem exchanging_the_two_headings_is_a_half_turn_of_the_mark_space (q : Num4) :
    markDirection (heldOfNum (exchangeHeadings q)) =
      halfTurnAboutFirst (markDirection (heldOfNum q)) := by
  ext <;>
    simp only [markDirection, heldOfNum, heldOf, exchangeHeadings, halfTurnAboutFirst, crossRe,
      crossIm, recA, recB] <;> ring

theorem changing_the_sign_on_one_heading_is_a_half_turn_of_the_mark_space (q : Num4) :
    markDirection (heldOfNum (signOnOneHeading q)) =
      halfTurnAboutThird (markDirection (heldOfNum q)) := by
  ext <;>
    simp only [markDirection, heldOfNum, heldOf, signOnOneHeading, halfTurnAboutThird, crossRe,
      crossIm, recA, recB] <;> push_cast <;> ring

theorem the_reverse_moves_no_direction (q : Num4) :
    markDirection (heldOfNum (reverseNum q)) = markDirection (heldOfNum q) := by
  ext <;>
    simp only [markDirection, heldOfNum, heldOf, reverseNum, crossRe, crossIm, recA, recB] <;>
    push_cast <;> ring

/-- The mirror image reverses every direction of the mark space. -/
theorem the_mirror_image_reverses_every_direction (q : Num4) :
    markDirection (heldOfNum (flipNum q)) = reverseDir (markDirection (heldOfNum q)) := by
  ext <;>
    simp only [markDirection, heldOfNum, heldOf, flipNum, reverseDir, crossRe, crossIm, recA,
      recB] <;> push_cast <;> ring

/-- The moves that go with the three changes of reading are turns of the mark space. -/
theorem the_changes_of_reading_are_turns_of_the_mark_space :
    IsTurnOfMarkSpace thirdTurn ∧ IsTurnOfMarkSpace halfTurnAboutFirst ∧
      IsTurnOfMarkSpace halfTurnAboutThird := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro u v
    simp only [dot3, thirdTurn]
    ring
  · intro u v
    ext <;> simp only [cross3, thirdTurn]
  · intro u v
    simp only [dot3, halfTurnAboutFirst]
    ring
  · intro u v
    ext <;> simp only [cross3, halfTurnAboutFirst] <;> ring
  · intro u v
    simp only [dot3, halfTurnAboutThird]
    ring
  · intro u v
    ext <;> simp only [cross3, halfTurnAboutThird] <;> ring

theorem a_turn_after_a_turn_is_a_turn (S T : APFPaper5.K3.V3 → APFPaper5.K3.V3)
    (hS : IsTurnOfMarkSpace S) (hT : IsTurnOfMarkSpace T) : IsTurnOfMarkSpace (S ∘ T) := by
  constructor
  · intro u v
    show dot3 (S (T u)) (S (T v)) = dot3 u v
    rw [hS.1, hT.1]
  · intro u v
    show S (T (cross3 u v)) = cross3 (S (T u)) (S (T v))
    rw [hT.2, hS.2]

theorem doing_nothing_is_a_turn : IsTurnOfMarkSpace id :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem three_third_turns_are_doing_nothing (v : APFPaper5.K3.V3) :
    thirdTurn (thirdTurn (thirdTurn v)) = v := rfl

/-- The reverse of every direction keeps the product of two directions and turns their cross product
over. -/
theorem the_reverse_of_every_direction_keeps_the_product_and_turns_the_cross_product_over :
    (∀ u v : APFPaper5.K3.V3, dot3 (reverseDir u) (reverseDir v) = dot3 u v) ∧
      (∀ u v : APFPaper5.K3.V3,
        reverseDir (cross3 u v) = smul3 (-1) (cross3 (reverseDir u) (reverseDir v))) := by
  constructor
  · intro u v
    simp only [dot3, reverseDir]
    ring
  · intro u v
    ext <;> simp only [cross3, reverseDir, smul3] <;> ring

/-- So the mirror image's move of the mark space is not a turn. -/
theorem the_reverse_of_every_direction_is_not_a_turn : ¬ IsTurnOfMarkSpace reverseDir := by
  intro h
  have e := h.2 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  have e3 := congrArg APFPaper5.K3.V3.z e
  simp only [cross3, reverseDir] at e3
  norm_num at e3

/-- The mark direction read along each of the three marks. -/
theorem the_mark_direction_read_along_each_mark (q : Num4) :
    markDirection (heldOfNum (turned 0 q)) = markDirection (heldOfNum q) ∧
      markDirection (heldOfNum (turned 1 q)) =
        smul3 2 (thirdTurn (markDirection (heldOfNum q))) ∧
      markDirection (heldOfNum (turned 2 q)) =
        smul3 4 (thirdTurn (thirdTurn (markDirection (heldOfNum q)))) := by
  refine ⟨rfl, reading_along_the_next_axis_is_a_third_of_a_turn_of_the_mark_space q, ?_⟩
  show markDirection (heldOfNum (relay (relay q))) = _
  rw [reading_along_the_next_axis_is_a_third_of_a_turn_of_the_mark_space,
    reading_along_the_next_axis_is_a_third_of_a_turn_of_the_mark_space]
  ext <;> simp only [smul3, thirdTurn] <;> ring

end APFPaper6.MarkWorld
