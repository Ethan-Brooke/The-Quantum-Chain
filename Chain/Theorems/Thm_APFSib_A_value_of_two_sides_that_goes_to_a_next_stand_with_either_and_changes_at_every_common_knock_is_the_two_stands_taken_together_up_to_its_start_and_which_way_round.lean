/-
name: APFSib_A_value_of_two_sides_that_goes_to_a_next_stand_with_either_and_changes_at_every_common_knock_is_the_two_stands_taken_together_up_to_its_start_and_which_way_round
title: A value of two sides that goes to a next stand with either and changes at every common knock is the two stands taken together, up to its start and which way round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, both turn it (Closet sib/Research/Both_turn_it_2026-12-23), 23 December 2026, 15:58 and 16:01. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. voids_is_one, only_one, they_tell_the_same: it is the value of Void 041, and there is no other.
 2. the_four_histories, what_is_left_is_ones_own, never_of_the_whole_room: what it leaves untold is one's own.
 3. same_turn_is_nothing_more: for one mark with one, the same after a turn of either is to read that value and nothing else.
 4. the_mirror_is_not: the mirror stands still at the common knock.
note: The four rules of such a value are premises, as in Auditor 303. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsAskedOfAValueOfTwoSides
import Theorems.Thm_APFSib_If_each_ring_between_two_sides_takes_the_step_of_either_wherever_it_starts_and_neither_family_is_recorded_both_sentences_of_P10_follow_of_whatever_is_read_of_those_rings
import Theorems.Thm_APFAuditor_If_each_step_of_a_side_takes_a_ring_to_one_of_its_two_next_stands_the_right_side_reversed_reverses_it_and_a_step_of_both_changes_it_then_all_steps_go_one_way_round
import Theorems.Thm_APFSib_If_the_two_at_one_place_are_one_occupant_whose_own_step_moves_both_sides_at_once_the_mirror_stands_still_and_what_is_held_between_them_has_one_turn
import Definitions.Def_APFSib_TheMarksOnTheRingsBetweenTwoSides
import Definitions.Def_APFAuditor_AStepToOneOfTheTwoNextStands
import Definitions.Def_APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver

set_option autoImplicit false

namespace APFSib.BothTurnIt

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.BothWays APFSib.OnlyOne

open APFBuilder.TheCommonKnock651 APFAuditor.Overlap303 APFSib.InOnePlace

/-- Void's value, up to where it starts: the steps of the two, taken together. It is one. -/
theorem voids_is_one (c : Stand) : Shared fun x y => on (on x y) c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Adjacent; revert c; decide
  · unfold Adjacent; revert c; decide
  · revert c; decide
  · revert c; decide

/-- **1. There is only one, up to where it starts and which hand.** -/
theorem only_one (z : Between) (h : Shared z) :
    (∀ x y, z x y = on (on x y) (z rest rest)) ∨ ∀ x y, z x y = on (reflected (on x y)) (z rest rest) := by
  obtain ⟨w, k⟩ := oneHand z h.first h.second h.over h.held
  have all : ∀ (P : Stand → Prop), P rest → (∀ y, P y → P (knock y)) → ∀ y, P y := by
    rintro P p s ⟨a, b⟩
    cases a <;> cases b
    · exact p
    · exact s _ (s _ (s _ p))
    · exact s _ p
    · exact s _ (s _ p)
  cases w
  · right
    have o₁ : ∀ x y c : Stand, on (reflected (on (knock x) y)) c = quarter false (on (reflected (on x y)) c) := by decide
    have o₂ : ∀ y c : Stand, on (reflected (on rest (knock y))) c = quarter false (on (reflected (on rest y)) c) := by decide
    refine all _ (all _ ?_ fun y e => ?_) fun x e y => ?_
    · generalize z rest rest = c; revert c; decide
    · rw [(k rest y).2, e, o₂]
    · rw [(k x y).1, e y, o₁]
  · exact Or.inl (from_its_start z ⟨fun x y => (k x y).1, fun x y => (k x y).2⟩)

/-- so any two such values tell exactly the same things apart -/
theorem they_tell_the_same (z : Between) (h : Shared z) (x y x' y' : Stand) : z x y = z x' y' ↔ on x y = on x' y' := by
  have a : ∀ p q c : Stand, on p c = on q c ↔ p = q := by decide
  have b : ∀ p q : Stand, reflected p = reflected q ↔ p = q := by decide
  rcases only_one z h with e | e
  · rw [e x y, e x' y', a]
  · rw [e x y, e x' y', a, b]

/-- **2. Void's four histories are all that it leaves untold:** the one some steps on, and the other as many back. -/
theorem the_four_histories (x y x' y' : Stand) : on x y = on x' y' ↔ ∃ i, x' = on i x ∧ y' = on (reflected i) y := by
  revert x y x' y'; decide

/-- **3. "A turn of either is the same turn" and "nothing more" are one sentence,** for one mark with one. A reading of the two sides is the same after
a turn of either exactly when it reads the shared value and nothing else. -/
theorem same_turn_is_nothing_more {X : Type} (z : Between) (h : Shared z) (f : Stand → Stand → X) :
    (∀ x y, f (knock x) y = f x (knock y)) ↔ ∀ x y x' y', z x y = z x' y' → f x y = f x' y' := by
  constructor
  · intro k
    have toRest : ∀ x y, f x y = f rest (on x y) := by
      have o : ∀ x y : Stand, on x (knock y) = on (knock x) y := by decide
      have r : ∀ y : Stand, on rest y = y := by decide
      have s : ∀ x, (∀ y, f x y = f rest (on x y)) → ∀ y, f (knock x) y = f rest (on (knock x) y) := fun x e y => by rw [k, e, o]
      rintro ⟨a, b⟩
      have p : ∀ y, f rest y = f rest (on rest y) := fun y => by rw [r]
      cases a <;> cases b
      · exact p
      · exact s _ (s _ (s _ p))
      · exact s _ p
      · exact s _ (s _ p)
    intro x y x' y' e
    rw [toRest x y, toRest x' y', (they_tell_the_same z h _ _ _ _).1 e]
  · intro k x y
    exact k _ _ _ _ ((they_tell_the_same z h _ _ _ _).2 ((by decide : ∀ x y : Stand, on (knock x) y = on x (knock y)) x y))

/-- **4. What is left over is one's own.** The shared value and how the one stands fix everything: also how the other stands, and the mirror. -/
theorem what_is_left_is_ones_own (z : Between) (h : Shared z) (x y y' : Stand) (e : z x y = z x y') : y = y' :=
  (by decide : ∀ x y y' : Stand, on x y = on x y' → y = y') x y y' ((they_tell_the_same z h _ _ _ _).1 e)

/-- **5. Of the whole room it is never so.** Where each side has a ring of its own that takes its own knock and not the other's, the room after a knock
of the one is not the room after a knock of the other. So P10's second sentence can only be said of a part: of what the two hold together. -/
theorem never_of_the_whole_room {S : Type} (a b : S → S) (own : S → Stand) (s : S) (mine : own (a s) = knock (own s)) (yours : own (b s) = own s) :
    a s ≠ b s := by
  intro e
  have n : ∀ q : Stand, knock q ≠ q := by decide
  exact n (own s) (by rw [← mine, e, yours])

/-- **6. And the mirror is not one:** it stands still at the common knock. -/
theorem the_mirror_is_not (c : Stand) : ¬ Shared fun x y => on (on x (reflected y)) c := by
  intro h
  exact h.held rest rest ((by decide : ∀ c : Stand,
    on (on (knock rest) (reflected (knock rest))) c = on (on rest (reflected rest)) c) c)

end APFSib.BothTurnIt
