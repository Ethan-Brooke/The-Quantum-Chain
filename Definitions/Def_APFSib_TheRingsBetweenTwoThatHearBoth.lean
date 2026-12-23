/-
name: APFSib_TheRingsBetweenTwoThatHearBoth
title: The rings between two that hear both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from "both are there", Closet c4acdf87d, 23 December 2026, on the author's words to him of 10:05 to 10:14; research, carried under record 196. Definitions are placed apart from theorems. No
 statement is changed.
status: definitions only.
statement: in words.
 HearsBoth: a step of either reaches the ring. between: those rings and no other. whole: each one's own two rings, and four between.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Atoms.Finite
import Definitions.Def_APFSib_APlaceOfTwoWhoseRingsAreAtAWayOfEachOrOfNone
import Theorems.Thm_APFSib_if_every_ring_at_a_place_of_two_is_held_and_none_is_ones_alone_each_sits_at_a_way_of_the_one_with_a_way_of_the_other_and_a_turn_of_either_is_one_act_and_it_is_pairOf

set_option autoImplicit false

namespace APFSib.Between

open APFSib.Everybodys APFSib.WhoseRing

variable {m n : ℕ} {Ring : Type}

/-- A ring that hears both: a step of either reaches it. -/
def HearsBoth (P : Place m n Ring) (r : Ring) : Prop := (P.first r).isSome ∧ (P.second r).isSome

/-- What is between the two: the rings that hear both, and no other. -/
def between (P : Place m n Ring) : Place m n {r // HearsBoth P r} where
  first r := P.first r.1
  second r := P.second r.1

/-- **6. A place with all of it.** Two ways each: the one's own two rings, the other's own two, and four between. -/
def whole : Place 2 2 (Fin 2 ⊕ Fin 2 ⊕ Fin 2 × Fin 2) where
  first := Sum.elim some (Sum.elim (fun _ => none) fun p => some p.1)
  second := Sum.elim (fun _ => none) (Sum.elim some fun p => some p.2)

end APFSib.Between
