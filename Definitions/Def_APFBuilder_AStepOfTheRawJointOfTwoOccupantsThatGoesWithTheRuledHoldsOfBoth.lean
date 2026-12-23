/-
name: APFBuilder_AStepOfTheRawJointOfTwoOccupantsThatGoesWithTheRuledHoldsOfBoth
title: A step of the raw joint of two occupants that goes with the ruled holds of both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's word of 07:55, "We can prove this with math: A hold of either of the two is a hold of what they hold."; research, under record 196.
status: definitions only.
statement: in words.
 firstStep, secondStep, changed: a knock of all the rings of the first, of the second, and the two changed over, as changes that add. GoesWithBoth: a step that goes with the knock of any one ring and the
 heading turn of any two, of either.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TwoOccupantsWithAnyNumberOfRingsAndHoldsOfTheFirstThatAreHoldsOfWhatTheTwoHold
import Definitions.Def_APFBuilder_AStepOfWhatTwoHoldThatIsMadeOfTheirTwoStepsAndNothingElse
import Theorems.Thm_APFBuilder_if_a_knock_of_one_ring_and_a_heading_turn_of_the_first_occupant_are_holds_of_what_two_hold_the_conditions_give_one_shared_turn_on_any_number_of_rings
import Theorems.Thm_APFBuilder_if_the_step_of_what_two_hold_is_made_of_their_two_steps_every_hold_of_either_is_a_hold_of_what_they_hold_and_with_change_over_one_turn_is_shared

set_option autoImplicit false

namespace APFBuilder.EveryHoldOfEither

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether APFBuilder.HoldsOfOne APFBuilder.OwnStepOfTheTwo

variable {I : Type*} [DecidableEq I]

/-- the first's own step on the raw joint, and the second's, as changes that add -/
def firstStep : Blocks I →+ Blocks I where
  toFun := first
  map_zero' := by funext i j a b; fin_cases a <;> simp [first, turnFirst]
  map_add' A B := by funext i j a b; fin_cases a <;> (simp [first, turnFirst]; try ring)

def secondStep : Blocks I →+ Blocks I where
  toFun := second
  map_zero' := by funext i j a b; fin_cases b <;> simp [second, turnSecond]
  map_add' A B := by funext i j a b; fin_cases b <;> (simp [second, turnSecond]; try ring)

def changed : Blocks I →+ Blocks I where
  toFun := across
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The step `T` of the whole raw joint goes with the ruled holds of the first, and of the second: the knock of any one
ring, and the heading turn of any two (rows 936 and 937). -/
structure GoesWithBoth (T : Blocks I →+ Blocks I) : Prop where
  ring1 : ∀ k A, T (knockRing k A) = knockRing k (T A)
  head1 : ∀ j k, j ≠ k → ∀ A, T (headTurn j k A) = headTurn j k (T A)
  ring2 : ∀ k A, T (across (knockRing k (across A))) = across (knockRing k (across (T A)))
  head2 : ∀ j k, j ≠ k → ∀ A, T (across (headTurn j k (across A))) = across (headTurn j k (across (T A)))

end APFBuilder.EveryHoldOfEither
