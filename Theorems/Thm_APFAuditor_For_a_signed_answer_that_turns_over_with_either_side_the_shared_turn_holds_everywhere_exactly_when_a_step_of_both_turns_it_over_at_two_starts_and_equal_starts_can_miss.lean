/-
name: APFAuditor_For_a_signed_answer_that_turns_over_with_either_side_the_shared_turn_holds_everywhere_exactly_when_a_step_of_both_turns_it_over_at_two_starts_and_equal_starts_can_miss
title: For a signed answer that turns over with either side the shared turn holds everywhere exactly when a step of both turns it over at two starts, and equal starts can miss
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. twoStarts: the two starts are both at rest, and the right side one step on.
 2. equalStartsMiss, changeIsWeaker: two controls.
note: P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TwoAnswersThatServeAsControls
import Theorems.Thm_APFSib_If_the_two_at_one_place_are_one_occupant_whose_own_step_moves_both_sides_at_once_the_mirror_stands_still_and_what_is_held_between_them_has_one_turn
import Definitions.Def_APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver

set_option autoImplicit false

namespace APFAuditor.Diagonal303

open APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.Proposition APFSib.TheCalculussRing

/-- Reversal on both inputs reduces the common-step test to two starts. -/
theorem twoStarts {G : Type} [AddCommGroup G] (J : Stand → Stand → G)
    (a : ∀ x y, J (reverse x) y = -J x y)
    (b : ∀ x y, J x (reverse y) = -J x y) :
    (∀ x y, J (knock x) y = J x (knock y)) ↔
      J (knock rest) (knock rest) = -J rest rest ∧
      J (knock rest) (knock (knock rest)) = -J rest (knock rest) := by
  have twice : ∀ y : Stand, knock (knock y) = reverse y := by decide
  have commute : ∀ y : Stand, knock (reverse y) = reverse (knock y) := by decide
  have four : ∀ y : Stand, y = rest ∨ y = knock rest ∨ y = reverse rest ∨
      y = reverse (knock rest) := by decide
  constructor
  · intro h
    have d := (APFSib.OnlyOne.held_is_one_turn J b).2 h
    exact ⟨d _ _,d _ _⟩
  · rintro ⟨h,k⟩
    rw [twice,b,neg_inj] at k
    have base : ∀ y, J (knock rest) y = J rest (knock y) := by
      intro y
      rcases four y with rfl|rfl|rfl|rfl
      · exact k
      · rw [twice,b,h]
      · rw [commute,b,b,k]
      · rw [commute,b,b,twice,b,h]
    have next : ∀ y, J (knock (knock rest)) y = J (knock rest) (knock y) := by
      intro y
      rw [base (knock y),twice,twice,a,b]
    intro x y
    rcases four x with rfl|rfl|rfl|rfl
    · exact base y
    · exact next y
    · rw [commute,a,a,base]
    · rw [commute,a,a,next]

theorem equalStartsMiss :
    (∀ x y, cross (reverse x) y = !cross x y ∧ cross x (reverse y) = !cross x y) ∧
    (∀ x, cross (knock x) (knock x) = !cross x x) ∧
    cross (knock rest) (knock (knock rest)) = cross rest (knock rest) ∧
    cross (knock rest) rest ≠ cross rest (knock rest) := by decide

theorem changeIsWeaker :
    (∀ x y, both (reverse x) y = -both x y ∧ both x (reverse y) = -both x y) ∧
    (∀ x y, both (knock x) (knock y) ≠ both x y) ∧
    both (knock rest) rest ≠ both rest (knock rest) ∧
    both (knock rest) (knock rest) ≠ -both rest rest := by decide

end APFAuditor.Diagonal303
