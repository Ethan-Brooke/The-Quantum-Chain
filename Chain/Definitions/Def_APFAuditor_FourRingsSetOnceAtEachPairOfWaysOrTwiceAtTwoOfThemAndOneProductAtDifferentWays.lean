/-
name: APFAuditor_FourRingsSetOnceAtEachPairOfWaysOrTwiceAtTwoOfThemAndOneProductAtDifferentWays
title: Four rings set once at each pair of ways, or twice at two of them, and one product at different ways
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 W, P, start: two ways, a place of two, and every ring at its first state. repeated, full: the two arrangements of four rings. one: one product, at the one's first way with the other's second.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoWithTheSameWaysHoldAndTheTwoChangedOver
import Theorems.Thm_APFSib_two_alike_at_one_place_hold_what_is_the_same_changed_over_or_the_reverse_and_no_third_so_of_four_numbers_they_hold_three_or_one_and_to_act_on_one_alone_tells_them_apart

set_option autoImplicit false

namespace APFAuditor.Roles298

open APFSib.Proposition APFSib.TwoAlike

abbrev W := Fin 2

abbrev P (R : Type) := Place (Fin 2) (fun _ => W) R

def start {R : Type} (_ : R) := (false,false)

/-- Four rings, each of both. Both ways of each member occur twice.
The second label repeats the first, missing both off-diagonal cells. -/
def repeated : P (W × W) := ⟨fun r _ => some r.1⟩

def full : P (W × W) :=
  APFSib.Proposition.both (W := fun _ => W) (fun i : W => i) (fun j : W => j)

/-- One calibrated product of two source rings with different way labels.
Swapping the names swaps the roles exactly. The table is not on one
exchange ray in its original, fixed coordinates. -/
def one : P (Unit × Unit) :=
  APFSib.Proposition.both (W := fun _ => W) (fun _ => 0) (fun _ => 1)

end APFAuditor.Roles298
