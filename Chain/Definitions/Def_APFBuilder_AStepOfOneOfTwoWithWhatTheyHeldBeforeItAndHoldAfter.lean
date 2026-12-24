/-
name: APFBuilder_AStepOfOneOfTwoWithWhatTheyHeldBeforeItAndHoldAfter
title: A step of one of two, with what they held before it and hold after
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: definitions only.
statement: in words.
 step: a step of the one or of the other. beforeAndAfter: what they held before a step and hold after. theFirstStepped: the yes or no. WhoSteppedIsOpen: it has no side. kept: the same for the tree's two places.
 stepOrBack: a step or a step back.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFB06_JointByTheTieWorldsOfTwoPlacesAndOfThree
import Definitions.Def_APFBuilder_ATailsChangeWhereTwoPathsMeet
import Theorems.Thm_APFBuilder_where_two_paths_meet_what_two_hold_is_the_sum_exactly_when_which_goes_on_as_which_is_not_in_it_and_one_sign_for_every_meeting_does_not_help_the_difference

set_option autoImplicit false

namespace APFBuilder.WhoSteppedHasNoSide

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFBuilder.TakenAndOpen

open APFBuilder.WhereTwoPathsMeet APFOriented APFPaper1.RecordOccupant

variable {m n : ℕ} {X Y : Type*}

/-- a step of the one, or a step of the other -/
def step (b : Bool) : Turns m n := if b then one₁ else one₂

/-- what they held before a step was taken and what they hold after it -/
def beforeAndAfter (r : Turns m n → X) (s : Turns m n × Bool) : (Turns m n → X) × (Turns m n → X) := (held r s.1, held r (s.1 + step s.2))

/-- "the first is the one that stepped": a yes or no about the first by itself -/
def theFirstStepped (_ : Unit) (s : Turns m n × Bool) : Bool := s.2

/-- **B06, "every member of the group has no side", said of what the two do.** A step has been taken. Given what they held before it and what
they hold after it, "the first is the one that stepped" has no side, in the tree's own `NoSide`. -/
def WhoSteppedIsOpen (r : Turns m n → X) : Prop :=
  ∀ s, NoSide theFirstStepped (fun w s' => beforeAndAfter r s' = w) {beforeAndAfter r s} ()

/-- **6. B06's own small world meets it.** The tree's two places, with the one joint record that they are alike. One of them is turned over.
That they were alike or not before, and are or are not after, leave "it was the first" with no side. -/
def kept (s : (Fin 2 → Bool) × Bool) : Bool × Bool :=
  (decide (s.1 0 = s.1 1), decide (APFB06.ByTheTie.TwoPlaces.turnOne (if s.2 then 0 else 1) s.1 0 =
    APFB06.ByTheTie.TwoPlaces.turnOne (if s.2 then 0 else 1) s.1 1))

/-- a step or a step back, of the one or of the other -/
def stepOrBack (p : Bool × Bool) : Turns m n := if p.2 then step p.1 else -step p.1

end APFBuilder.WhoSteppedHasNoSide
