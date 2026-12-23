/-
name: APFBuilder_WhoSteppedAtAPlaceOfHeldRingsAndEveryRingThereHeld
title: Who stepped at a place of held rings, and every ring there held
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: definitions only.
statement: in words.
 theFirst: the yes or no "the first is the one that stepped". WhoIsOpen: it has no side, given how every ring stood before a step and stands after. EveryRingIsHeld: some step there moves it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFPaper1_RecordOccupant
import Definitions.Def_APFSib_WhatTwoWithTheSameWaysHoldAndTheTwoChangedOver
import Theorems.Thm_APFSib_two_alike_at_one_place_hold_what_is_the_same_changed_over_or_the_reverse_and_no_third_so_of_four_numbers_they_hold_three_or_one_and_to_act_on_one_alone_tells_them_apart

set_option autoImplicit false

namespace APFBuilder.TheClauseGivesB

open APFSib.Proposition APFSib.TwoAlike APFPaper1.RecordOccupant

variable {Two : Fin 2 → Type} {Ring : Type}

/-- "the first is the one that stepped" -/
def theFirst (_ : Unit) (s : (Ring → Bool × Bool) × Fin 2) : Bool := decide (s.2 = 0)

/-- **B06's clause, said of a step at the place.** Given how every ring there stood before a step and how it stands after, "the first is the one
that stepped" has no side. -/
def WhoIsOpen (P : Place (Fin 2) Two Ring) : Prop :=
  ∀ x t, NoSide theFirst (fun w (s : (Ring → Bool × Bool) × Fin 2) => (s.1, P.step s.2 s.1) = w) {(x, P.step t x)} ()

/-- **"Every ring at a place is held":** some step there moves it. -/
def EveryRingIsHeld (P : Place (Fin 2) Two Ring) : Prop := ∀ r, ∃ t x, P.step t x r ≠ x r

end APFBuilder.TheClauseGivesB
