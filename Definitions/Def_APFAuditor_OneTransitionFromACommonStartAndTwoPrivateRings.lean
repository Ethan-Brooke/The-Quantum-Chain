/-
name: APFAuditor_OneTransitionFromACommonStartAndTwoPrivateRings
title: One transition from a common start, and two private rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Room: a state of every ring. openAt: who stepped has no side, given the first's step from one start. split: two rings, one of each of the two alone.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhoSteppedAtAPlaceOfHeldRingsAndEveryRingThereHeld
import Theorems.Thm_APFBuilder_each_ring_at_a_place_of_two_is_a_way_of_everything_there_exactly_when_who_stepped_has_no_side_and_every_ring_is_held_and_that_does_not_make_the_two_alike

set_option autoImplicit false

namespace APFAuditor.Cut298

open APFSib.Proposition APFBuilder.TheClauseGivesB APFPaper1.RecordOccupant

variable {Two : Fin 2 → Type} {R : Type}

abbrev Room (R : Type) := R → Bool × Bool

def openAt (P : Place (Fin 2) Two R) (x : Room R) :=
  NoSide theFirst (fun w (s : Room R × Fin 2) => (s.1, P.step s.2 s.1) = w)
    {(x, P.step 0 x)} ()

def split : Place (Fin 2) (fun _ => Unit) (Fin 2) :=
  ⟨fun r t => if r = t then some () else none⟩

end APFAuditor.Cut298
