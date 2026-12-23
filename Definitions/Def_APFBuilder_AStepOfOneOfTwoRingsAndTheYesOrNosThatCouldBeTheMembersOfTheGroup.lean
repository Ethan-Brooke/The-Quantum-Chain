/-
name: APFBuilder_AStepOfOneOfTwoRingsAndTheYesOrNosThatCouldBeTheMembersOfTheGroup
title: A step of one of two rings, and the yes or no's that could be the members of the group
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the Auditor's answer that B06's clause does not by itself cover who stepped; the author, 11:05, "msgs"; research, under record 196.
status: definitions only.
statement: in words.
 Move, ends: where each ring starts, who steps, and where they end. byDifference, bySum: what is told before and after. EveryMemberOpen: every member of a group has no side at every step. withTheEnd, withWho: two groups of
 five. low, high: the two yes or no's of a phase. WhatOneHasDoneIsOpen: for any number of rings, all that the one has done is open.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AStepOfOneOfTwoWithWhatTheyHeldBeforeItAndHoldAfter
import Theorems.Thm_APFBuilder_if_who_stepped_has_no_side_given_what_two_held_before_and_hold_after_then_what_they_hold_is_the_sum_and_the_difference_gives_it_a_side

set_option autoImplicit false

namespace APFBuilder.WhichGroup

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFBuilder.WhoSteppedHasNoSide APFPaper1.RecordOccupant

/-- a step: where the one's ring starts, where the other's starts, and whether it is the one that steps -/
abbrev Move := ZMod 4 × ZMod 4 × Bool

def ends (s : Move) : ZMod 4 × ZMod 4 := (s.1 + if s.2.2 then 1 else 0, s.2.1 + if s.2.2 then 0 else 1)

/-- what the difference tells, before the step and after -/
def byDifference (s : Move) : ZMod 4 × ZMod 4 := (s.1 - s.2.1, (ends s).1 - (ends s).2)

/-- what the sum tells, before the step and after -/
def bySum (s : Move) : ZMod 4 × ZMod 4 := (s.1 + s.2.1, (ends s).1 + (ends s).2)

/-- "every member of the group has no side", at every step, given what is told before it and after -/
def EveryMemberOpen {D T : Type*} (reads : D → Move → Bool) (tells : Move → T) : Prop :=
  ∀ s d, NoSide reads (fun w y => tells y = w) {tells s} d

def low (a : ZMod 4) : Bool := decide (a = 1 ∨ a = 3)

def high (a : ZMod 4) : Bool := decide (a = 2 ∨ a = 3)

/-- the four yes or no's of the two starts, with where the one's ring ends -/
def withTheEnd (i : Fin 5) (s : Move) : Bool := (![low s.1, high s.1, low s.2.1, high s.2.1, low (ends s).1] : Fin 5 → Bool) i

/-- the same four, with who stepped -/
def withWho (i : Fin 5) (s : Move) : Bool := (![low s.1, high s.1, low s.2.1, high s.2.1, s.2.2] : Fin 5 → Bool) i

variable {m n : ℕ} {X : Type*}

/-- **"No one member alone", said of the two and not of each yes or no.** Given what they held before a step and hold after, all that the one
has done is open: its rings may have started turned by any `t` more, and it may have been the one that stepped or not. -/
def WhatOneHasDoneIsOpen (r : Turns m n → X) : Prop :=
  ∀ (s : Turns m n × Bool) (t : ZMod 4) (b : Bool), ∃ y : Turns m n × Bool,
    beforeAndAfter r y = beforeAndAfter r s ∧ (∀ i, y.1.1 i = s.1.1 i + t) ∧ y.2 = b

end APFBuilder.WhichGroup
