/-
name: APFSib_If_the_two_at_one_place_are_one_occupant_whose_own_step_moves_both_sides_at_once_the_mirror_stands_still_and_what_is_held_between_them_has_one_turn
title: If the two at one place are one occupant whose own step moves both sides at once the mirror stands still and what is held between them has one turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, there is only one (Closet sib/Research/There_is_only_one_2026-12-23), 23 December 2026, 15:03 to 15:07. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. reflected_is_the_mirror, the_mirror_stays, the_pair_goes_over, self_with_self: along that step the mirror is the very same family, and the pair goes right over.
 2. held_is_one_turn, to_stay_is_the_mirror, for_a_yes_or_no: it changes at each such step exactly when a turn of either side is the same turn.
 3. apart_the_mirror_moves, three_is_not_covered, not_a_quarter: where it stops.
note: The author's word of 15:05 to Sib is that the two at one place are one occupant, so its own step moves both sides at once. It is not an install and not numbered. It is as strong as the shared turn, since statement 2 goes both ways. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver
import Theorems.Thm_APFSib_If_the_adding_sentence_reaches_what_two_hold_together_whatever_is_read_of_it_goes_by_the_pairs_of_their_two_numbers_and_nothing_more_and_a_turn_of_either_is_one_turn
import Definitions.Def_APFSib_WhatTwoHoldTogetherAsAFamilyOfPairsAndReadingOnlyThroughMultiplicity

set_option autoImplicit false

namespace APFSib.OnlyOne

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere

theorem reflected_is_the_mirror (q : Stand) : num (reflected q) = star (num q) := by revert q; decide

variable {V₀ V₁ : Type}

/-- **1. When the one takes its own step, the mirror does not move.** It is the very same family, sums and all: a mark that stays drawn. -/
theorem the_mirror_stays (s : Family V₀) (t : Family V₁) : facing (stepped s) (stepped t) = facing s t := by
  have o : ∀ y : Stand, knock (reflected (knock y)) = reflected y := by decide
  have e : stepped ((stepped t).map fun m => (m.1, reflected m.2)) = t.map fun m => (m.1, reflected m.2) := by
    rw [stepped, stepped, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun m _ => by simp [o]
  rw [facing, one_turn, e, facing]

/-- **2. And the pair goes right over:** every mark of it. A mark that re-enters. -/
theorem the_pair_goes_over (s : Family V₀) (t : Family V₁) : together (stepped s) (stepped t) = over (together s t) := by
  have o : ∀ x y : Stand, on (knock x) (knock y) = reverse (on x y) := by decide
  induction s using Multiset.induction_on with
  | empty => rw [show stepped (0 : Family V₀) = 0 from rfl, Nowhere.none, Nowhere.none]; rfl
  | cons a s ih =>
    have e : stepped (a ::ₘ s) = {(a.1, knock a.2)} + stepped s := by simp [stepped]
    have a₂ : ∀ p q : Family (V₀ × V₁), over (p + q) = over p + over q := fun p q => by simp [over]
    rw [e, beside, ih, ← Multiset.singleton_add, beside, a₂, one_with, one_with]
    refine congrArg (· + over (together s t)) ?_
    rw [stepped, over, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun n _ => by simp [o]

/-- **3. The mirror of self with self is no way at all, it is a size:** the number times its own reflection. -/
theorem self_with_self [DecidableEq V₀] (s : Family V₀) (k : V₀) : number (facing s s) (k, k) = (number s k).norm := by
  have r : number (s.map fun m => (m.1, reflected m.2)) k = star (number s k) := by
    induction s using Multiset.induction_on with
    | empty => simp [number_zero]
    | cons a s ih =>
      rw [Multiset.map_cons, number_cons, number_cons, ih, star_add]; by_cases h : a.1 = k <;> simp [h, reflected_is_the_mirror]
  rw [facing, Nowhere.its_number, r, Zsqrtd.norm_eq_mul_conj]

section reading

variable {G : Type} [AddCommGroup G]

/-- **4. P10's second sentence from "held".** Let something be read of how the two sides stand. A side turned over turns it over, and it is asked of
one side only. Then it re-enters along the own step of the one, changing at every step, exactly when a turn of either side is the same turn. -/
theorem held_is_one_turn (J : Stand → Stand → G) (c : ∀ x y, J x (reverse y) = -J x y) :
    (∀ x y, J (knock x) (knock y) = -J x y) ↔ ∀ x y, J (knock x) y = J x (knock y) := by
  have k : ∀ y : Stand, knock (knock y) = reverse y := by decide
  constructor
  · intro h x y
    have a := h x (knock y); rw [k, c] at a; exact neg_injective a
  · intro h x y; rw [h, k, c]

/-- **5. The mirror's rule is that it stays.** -/
theorem to_stay_is_the_mirror (J : Stand → Stand → G) (c : ∀ x y, J x (reverse y) = -J x y) :
    (∀ x y, J (knock x) (knock y) = J x y) ↔ ∀ x y, J (knock x) y = -J x (knock y) := by
  have k : ∀ y : Stand, knock (knock y) = reverse y := by decide
  constructor
  · intro h x y
    have a := h x (knock y); rw [k, c] at a; rw [← a, neg_neg]
  · intro h x y; rw [h, k, c, neg_neg]

end reading

/-- **6. For a yes or no,** such as each of builder 650's contacts, the same: it re-enters at every own step just when the turn is shared. -/
theorem for_a_yes_or_no (f : Stand → Stand → Bool) (c : ∀ x y, f x (reverse y) = !f x y) :
    ((∀ x y, f (knock x) (knock y) = !f x y) ↔ ∀ x y, f (knock x) y = f x (knock y)) ∧
    ((∀ x y, f (knock x) (knock y) = f x y) ↔ ∀ x y, f (knock x) y = !f x (knock y)) := by
  have k : ∀ y : Stand, knock (knock y) = reverse y := by decide
  refine ⟨⟨fun h x y => ?_, fun h x y => by rw [h, k, c]⟩, ⟨fun h x y => ?_, fun h x y => by rw [h, k, c, Bool.not_not]⟩⟩
  · have a := h x (knock y); rw [k, c] at a; exact Bool.not_inj a
  · have a := h x (knock y); rw [k, c] at a; rw [← a, Bool.not_not]

/-- **7. If the two sides can step apart, the mirror moves as well,** and nothing is shut out. So "only one" does the work. -/
theorem apart_the_mirror_moves : ∀ x y : Stand, on (knock x) (reflected y) ≠ on x (reflected y) ∧ on x (reflected (knock y)) ≠ on x (reflected y) := by decide

/-- **8. With three sides it is not enough.** The pair of two with the reflection of a third moves at the own step of the one. -/
theorem three_is_not_covered : ∀ x y z : Stand, on (on (knock x) (knock y)) (reflected (knock z)) ≠ on (on x y) (reflected z) := by decide

/-- **9. The own step is not one quarter of the ring between.** No ring that turns over with each side can take a single quarter when both step. So
the ring between is knocked once for each side, a half turn: record 235. -/
theorem not_a_quarter : ¬ ∃ z : Stand → Stand → Stand, (∀ x y, z (reverse x) y = reverse (z x y)) ∧ (∀ x y, z x (reverse y) = reverse (z x y)) ∧
    ∀ x y, z (knock x) (knock y) = knock (z x y) := by
  rintro ⟨z, a, b, h⟩
  have k : ∀ y : Stand, knock (knock y) = reverse y := by decide
  have r : ∀ y : Stand, reverse (reverse y) = y := by decide
  have e := h (knock rest) (knock rest)
  rw [h rest rest, k, k, a, b, r] at e
  revert e; generalize z rest rest = q; revert q; decide

end APFSib.OnlyOne
