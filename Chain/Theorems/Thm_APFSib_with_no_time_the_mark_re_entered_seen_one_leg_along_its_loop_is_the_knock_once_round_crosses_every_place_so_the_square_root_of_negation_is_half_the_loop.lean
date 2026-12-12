/-
APF Foundation Ledger — theorem node (Sib, counting pass 16, 2026-12-11; not gated, not reviewed)
name: APFSib_with_no_time_the_mark_re_entered_seen_one_leg_along_its_loop_is_the_knock_once_round_crosses_every_place_so_the_square_root_of_negation_is_half_the_loop
title: With no time, the mark re-entered, seen one leg along its loop, is the knock; once round crosses every place, so the square root of negation is half the loop
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 10:12 ("no - time is not in the foundation, try harder"). Built on the master's
 knock (record 122) and this packet's definition file of pass 16.
status: PROVED (standard axioms).
statement: (1) Seen one leg further along its loop, the mark re-entered shows the knock of what it showed. (2) Once
 round the loop, two legs, every place is crossed; twice round, nothing changes. (3) No reading of the mark
 re-entered is kept by going round its loop once. (4) Crossed on both legs (f = ⟨⟨f⟩⟩), once round changes nothing
 and some reading is kept by one leg. (5) With its two sides as one place, one leg is the whole loop and the shift
 is the crossing itself. (6) On three places with one mark, once round crosses every place, but two legs are no
 crossing that undoes itself and fixes nothing.
note: The derivation, with no time. What is used: the expression f = ⟨f⟩ itself (one mark; the form re-enters its
 own inside, so the loop from the inside out through the mark and back by re-entry crosses the mark once); a
 distinction's two sides are two places (Laws of Form's distinction); the law of crossing. A reading gives each side
 a value; seeing the form from one leg further along its loop is a change of standpoint, not a moment. Then: the
 square root of negation is one leg (item 1), negation is once round (item 2), the law of crossing is twice round,
 and f = ⟨f⟩ has no value apart from its standpoint (item 3). The controls show each part is needed: two crossings
 give a value and no root (4); one place gives no root (5); a third place gives a cube root, not a square root (6).
 Time comes after: a run is going round the loop leg by leg, a step is a leg, and record 122 part 2's "own step of
 re-entry" is the occupant seen one leg along its own loop. Counting pass 15's FP2 (time is passing) is withdrawn
 on the author's word of 10:12; this file stands in its place.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheLoopOfAFormWithNoTimeItsPlacesTheLegIntoEachAndWhetherItCrossesAMarkAReadingSeenOneLegAlong
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace APFSib.LoopOfAForm

open APFPaper5.K2.RunOfKnocks

/-- **1. Seen one leg further along its loop, the mark re-entered shows the knock of what it showed.** -/
theorem one_leg_along_the_loop_of_the_mark_re_entered_is_the_knock (v : Fin 2 → Bool) :
    (markReEntered.shift v 0, markReEntered.shift v 1) = knock (v 0, v 1) := by
  simp [Loop.shift, markReEntered, knock]

/-- **2. Once round its loop, two legs, every place is crossed; twice round, nothing changes.** Going round the loop
crosses the one mark once: the monodromy is the crossing, and the law of crossing is going round twice. -/
theorem once_round_the_loop_of_the_mark_re_entered_crosses_every_place_and_twice_round_changes_nothing :
    (∀ v : Fin 2 → Bool, ∀ p, markReEntered.shift (markReEntered.shift v) p = !v p) ∧
    ∀ v : Fin 2 → Bool, markReEntered.shift (markReEntered.shift (markReEntered.shift (markReEntered.shift v))) = v := by
  constructor
  · intro v p
    have key : ∀ a b : Bool, ∀ p : Fin 2,
        markReEntered.shift (markReEntered.shift (fun q => if q = 0 then a else b)) p =
          !(fun q : Fin 2 => if q = 0 then a else b) p := by decide
    have hv : (fun q : Fin 2 => if q = 0 then v 0 else v 1) = v := by
      funext q; match q with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have := key (v 0) (v 1) p
    rwa [hv] at this
  · intro v
    have key : ∀ a b : Bool,
        markReEntered.shift (markReEntered.shift (markReEntered.shift (markReEntered.shift
          (fun q => if q = 0 then a else b)))) = (fun q : Fin 2 => if q = 0 then a else b) := by decide
    have hv : (fun q : Fin 2 => if q = 0 then v 0 else v 1) = v := by
      funext q; match q with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have := key (v 0) (v 1)
    rwa [hv] at this

/-- **3. No reading of the mark re-entered is seen alike from every standpoint on its loop:** none is kept by going
round once. The form has no value apart from where it is seen from. -/
theorem no_reading_of_the_mark_re_entered_is_kept_by_going_round_its_loop :
    ∀ v : Fin 2 → Bool, markReEntered.shift (markReEntered.shift v) ≠ v := by
  intro v h
  have := congrFun h 0
  rw [once_round_the_loop_of_the_mark_re_entered_crosses_every_place_and_twice_round_changes_nothing.1 v 0] at this
  revert this; cases v 0 <;> decide

/-- **4. Crossed on both legs, the loop changes nothing once round, and a reading is kept by one leg:** f = ⟨⟨f⟩⟩
has a value, and no square root of the crossing is there. -/
theorem crossed_on_both_legs_the_loop_changes_nothing_once_round_and_a_reading_is_kept :
    (∀ v : Fin 2 → Bool, crossedOnBothLegs.shift (crossedOnBothLegs.shift v) = v) ∧
    ∃ v : Fin 2 → Bool, crossedOnBothLegs.shift v = v := by
  refine ⟨fun v => ?_, ⟨fun p => decide (p = 0), by decide⟩⟩
  have key : ∀ a b : Bool, crossedOnBothLegs.shift (crossedOnBothLegs.shift (fun q => if q = 0 then a else b)) =
      (fun q : Fin 2 => if q = 0 then a else b) := by decide
  have hv : (fun q : Fin 2 => if q = 0 then v 0 else v 1) = v := by
    funext q; match q with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have := key (v 0) (v 1)
  rwa [hv] at this

/-- **5. With its two sides as one place, one leg is the whole loop:** the shift is the crossing itself, and going
round twice changes nothing. -/
theorem with_its_sides_as_one_place_one_leg_is_the_whole_loop_and_the_shift_is_the_crossing (v : Unit → Bool) :
    sidesAsOnePlace.shift v () = !v () ∧ sidesAsOnePlace.shift (sidesAsOnePlace.shift v) = v := by
  refine ⟨by simp [Loop.shift, sidesAsOnePlace], ?_⟩
  funext u; cases u; simp [Loop.shift, sidesAsOnePlace]

/-- **6. On a loop of three places crossing one mark, once round crosses every place, but no crossing that undoes
itself and fixes nothing is two legs of it.** -/
theorem on_three_places_with_one_mark_two_legs_are_no_crossing :
    (∀ v : Fin 3 → Bool, ∀ p,
      threePlacesOneMark.shift (threePlacesOneMark.shift (threePlacesOneMark.shift v)) p = !v p) ∧
    ¬ ∃ C : (Fin 3 → Bool) → (Fin 3 → Bool), (∀ v, C (C v) = v) ∧ (∀ v, C v ≠ v) ∧
      ∀ v, threePlacesOneMark.shift (threePlacesOneMark.shift v) = C v := by
  constructor
  · decide
  · rintro ⟨C, hC2, -, hS⟩
    have := hC2 (fun _ => false)
    rw [← hS (fun _ => false), ← hS] at this
    revert this; decide

end APFSib.LoopOfAForm
