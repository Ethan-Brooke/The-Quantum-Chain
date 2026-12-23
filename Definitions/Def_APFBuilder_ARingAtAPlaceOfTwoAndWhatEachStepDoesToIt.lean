/-
name: APFBuilder_ARingAtAPlaceOfTwoAndWhatEachStepDoesToIt
title: A ring at a place of two, and what each step does to it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: definitions only.
statement: in words.
 Turning: how far the ring turns at a step of each. Everybodys, Nobodys: it turns at both, or at neither. SaysNotWho: who stepped has no side, given how the ring stood before and after.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AStepOfOneOfTwoWithWhatTheyHeldBeforeItAndHoldAfter
import Theorems.Thm_APFBuilder_if_who_stepped_has_no_side_given_what_two_held_before_and_hold_after_then_what_they_hold_is_the_sum_and_the_difference_gives_it_a_side

set_option autoImplicit false

namespace APFBuilder.TheTwoHalves

open APFSib.TheForkOnAnyRings APFBuilder.WhoSteppedHasNoSide APFPaper1.RecordOccupant

variable {m n : ℕ}

/-- A ring at the place: it turns by `s` at a step of the first, and by `t` at a step of the second. -/
def Turning (z : Turns m n → ZMod 4) (s t : ZMod 4) : Prop := ∀ x, z (x + one₁) = z x + s ∧ z (x + one₂) = z x + t

/-- everybody's: it takes the one step at every step, whoever takes it -/
def Everybodys (z : Turns m n → ZMod 4) : Prop := Turning z 1 1

/-- nobody's: no step moves it -/
def Nobodys (z : Turns m n → ZMod 4) : Prop := Turning z 0 0

/-- what that ring says of who stepped, given how it stood before and after -/
def SaysNotWho (z : Turns m n → ZMod 4) : Prop :=
  ∀ s : Turns m n × Bool, NoSide theFirstStepped (fun w s' => (z s'.1, z (s'.1 + step s'.2)) = w) {(z s.1, z (s.1 + step s.2))} ()

end APFBuilder.TheTwoHalves
