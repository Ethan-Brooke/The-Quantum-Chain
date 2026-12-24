/-
name: APFAuditor_If_each_step_of_a_side_takes_a_ring_to_one_of_its_two_next_stands_the_right_side_reversed_reverses_it_and_a_step_of_both_changes_it_then_all_steps_go_one_way_round
title: If each step of a side takes a ring to one of its two next stands, the right side reversed reverses it and a step of both changes it, then all steps go one way round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. overlapIff: on the rings of both sides the two turns agree exactly when the directions do, if there is such a ring.
 2. square, moving, oneHand: the direction of a step is not fixed beforehand.
note: It is of a ring with four stands and every setting of the two sides. That one is held so on an actual run is not shown. Which way round is not said. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AStepToOneOfTheTwoNextStands
import Theorems.Thm_APFBuilder_If_what_stands_between_two_occupants_is_rings_that_tell_of_both_each_is_a_ring_that_both_own_and_it_takes_the_one_turn_of_either_the_same_way_round
import Theorems.Thm_APFSib_A_step_of_a_side_is_one_step_of_the_ring_between_and_the_own_step_of_the_one_turns_it_right_over_and_held_along_that_step_both_sides_go_the_same_way_round
import Definitions.Def_APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt
import Definitions.Def_APFSib_ARingBetweenTwoSidesAndAStepOfASide

set_option autoImplicit false

namespace APFAuditor.Overlap303

open APFBuilder.TheCommonKnock651 APFSib.ThisIsAdditivity APFSib.Proposition
  APFSib.PutTogether APFSib.TheCalculussRing

/-- For one nonempty overlap the necessary hand agreement is local.
Without overlap the equality on the intersection has no content. -/
theorem overlapIff {ι : Type} (a b : ι → Bool) (w v : Bool) (q : Rings ι) :
    (∀ r, a r = true ∧ b r = true → turnAs w a q r = turnAs v b q r) ↔
      ((∃ r, a r = true ∧ b r = true) → w = v) := by
  constructor
  · rintro h ⟨r,e⟩
    exact (the_same_way_round e w v q).1 (h r e)
  · intro h r e
    exact (the_same_way_round e w v q).2 (h ⟨r,e⟩)

theorem square (p q r : Stand) (a : Adjacent p q) (b : Adjacent q r) (c : r ≠ p) :
    r = reverse p := by
  unfold Adjacent at a b
  exact (by decide : ∀ x y z : Stand,
    (y = knock x ∨ y = knock (reverse x)) →
    (z = knock y ∨ z = knock (reverse y)) → z ≠ x → z = reverse x) p q r a b c

/-- The motion is tested on the actual ring, before any many-to-one reading.
Reversal on the right alone suffices. No fixed choice of forward sign. -/
theorem moving (z : Stand → Stand → Stand)
    (a : ∀ x y, Adjacent (z x y) (z (knock x) y))
    (b : ∀ x y, Adjacent (z x y) (z x (knock y)))
    (r : ∀ x y, z x (reverse y) = reverse (z x y)) :
    (∀ x y, z (knock x) (knock y) ≠ z x y) ↔
    (∀ x y, z (knock x) y = z x (knock y)) := by
  have twice : ∀ x : Stand, knock (knock x) = reverse x := by decide
  constructor
  · intro h x y
    have c := square _ _ _ (a x (knock y)) (b (knock x) (knock y)) (h x (knock y))
    rw [twice,r] at c
    exact (by decide : ∀ p q : Stand, reverse p = reverse q → p = q) _ _ c
  · intro h x y
    rw [h,twice,r]
    exact (by decide : ∀ p : Stand, reverse p ≠ p) _

/-- With the same conditions the direction of all steps is fixed by
the first edge. The calibration chooses which of the two directions it is. -/
theorem oneHand (z : Stand → Stand → Stand)
    (a : ∀ x y, Adjacent (z x y) (z (knock x) y))
    (b : ∀ x y, Adjacent (z x y) (z x (knock y)))
    (r : ∀ x y, z x (reverse y) = reverse (z x y))
    (h : ∀ x y, z (knock x) (knock y) ≠ z x y) :
    ∃ w, ∀ x y, z (knock x) y = quarter w (z x y) ∧ z x (knock y) = quarter w (z x y) := by
  have eq := (moving z a b r).1 h
  have twice : ∀ y : Stand, knock (knock y) = reverse y := by decide
  have start : ∃ w, z rest (knock rest) = quarter w (z rest rest) := by
    rcases b rest rest with p | p
    · exact ⟨true,p⟩
    · exact ⟨false,p.trans (by rw [quarter,if_neg (by decide),← twice])⟩
  obtain ⟨w,init⟩ := start
  have step : ∀ s, quarter w (quarter w s) = reverse s :=
    (by decide : ∀ d s, quarter d (quarter d s) = reverse s) w
  have all : ∀ P : Stand → Prop, P rest → (∀ t, P t → P (knock t)) → ∀ s, P s := by
    intro P e k t
    have f : ∀ x, x = rest ∨ x = knock rest ∨ x = knock (knock rest) ∨
        x = knock (knock (knock rest)) := by decide
    rcases f t with rfl|rfl|rfl|rfl
    · exact e
    · exact k _ e
    · exact k _ (k _ e)
    · exact k _ (k _ (k _ e))
  have row : ∀ y, z rest (knock y) = quarter w (z rest y) := by
    refine all (fun y => z rest (knock y) = quarter w (z rest y)) init ?_
    intro y ih
    rw [twice,r,ih,step]
  have full : ∀ x y, z x (knock y) = quarter w (z x y) := by
    refine all (fun x => ∀ y, z x (knock y) = quarter w (z x y)) row ?_
    intro x ih y
    rw [eq x (knock y),eq x y,ih (knock y)]
  exact ⟨w,fun x y => ⟨(eq x y).trans (full x y),full x y⟩⟩

end APFAuditor.Overlap303
