/-
name: APFSib_A_step_of_a_side_is_one_step_of_the_ring_between_and_the_own_step_of_the_one_turns_it_right_over_and_held_along_that_step_both_sides_go_the_same_way_round
title: A step of a side is one step of the ring between and the own step of the one turns it right over, and held along that step both sides go the same way round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, there is only one (Closet sib/Research/There_is_only_one_2026-12-23), 23 December 2026, 15:03 to 15:07. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 they_agree, the_clash, from_the_one_to_the_sides: records 245 and 248 said of a side, record 235 of the one, and back from the one to the sides.
note: The author's word of 15:05 to Sib is that the two at one place are one occupant, so its own step moves both sides at once. It is not an install and not numbered. Whether records 245 and 248 are to be read of the two sides is asked of him. Which way round is not said. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARingBetweenTwoSidesAndAStepOfASide
import Theorems.Thm_APFSib_If_the_two_at_one_place_are_one_occupant_whose_own_step_moves_both_sides_at_once_the_mirror_stands_still_and_what_is_held_between_them_has_one_turn
import Definitions.Def_APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver

set_option autoImplicit false

namespace APFSib.BothWays

open APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.Proposition

/-- **1. They agree.** If a step of a side is one step of the ring between, then the own step of the one, both sides at once, turns it right over.
That is record 235, and it changes at every own step: it is held. -/
theorem they_agree (z : Between) (h : OfTheSides z) : (∀ x y, z (knock x) (knock y) = reverse (z x y)) ∧ ∀ x y, z (knock x) (knock y) ≠ z x y := by
  have k : ∀ q : Stand, knock (knock q) = reverse q := by decide
  have n : ∀ q : Stand, reverse q ≠ q := by decide
  have a : ∀ x y, z (knock x) (knock y) = reverse (z x y) := fun x y => by rw [h.1, h.2, k]
  exact ⟨a, fun x y => by rw [a]; exact n _⟩

/-- **2. Where they would clash.** Let the one own step move both sides, and let the ring between take only ONE step at it. Then no ring between
turns over with each side: nothing would be held. So "that one step" of record 248 is said of a side's step. -/
theorem the_clash : ¬ ∃ z : Between, (∀ x y, z (reverse x) y = reverse (z x y)) ∧ (∀ x y, z x (reverse y) = reverse (z x y)) ∧
    ∀ x y, z (knock x) (knock y) = knock (z x y) := APFSib.OnlyOne.not_a_quarter

/-- **3. Going back from the one to the sides.** Let each side's step move the ring between by one step, forward or back, the same at every stand.
Then "held" along the one own step leaves both forward or both back, and shuts out the mirror. Which way is the hand, and is open. -/
theorem from_the_one_to_the_sides (z : Between) (f g : Bool)
    (a : ∀ x y, z (knock x) y = if f then knock (z x y) else knock (reverse (z x y)))
    (b : ∀ x y, z x (knock y) = if g then knock (z x y) else knock (reverse (z x y)))
    (held : ∀ x y, z (knock x) (knock y) ≠ z x y) : f = g := by
  have h := held rest rest
  rw [a, b] at h
  have d : ∀ (f g : Bool) (q : Stand), (if f then knock (if g then knock q else knock (reverse q))
      else knock (reverse (if g then knock q else knock (reverse q)))) ≠ q → f = g := by decide
  exact d f g _ h

end APFSib.BothWays
