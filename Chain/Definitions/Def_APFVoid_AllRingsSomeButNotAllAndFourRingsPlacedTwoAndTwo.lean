/-
name: APFVoid_AllRingsSomeButNotAllAndFourRingsPlacedTwoAndTwo
title: All rings, some but not all, and four rings placed two and two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 allRings, proper: every ring chosen; some chosen and some not. leftTwo: the first two of four.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_AKnockOfASetOfRingsWhereAWordCarriesItAndARoomWhoseDrawnReadingsAreMarked
import Theorems.Thm_APFVoid_a_knock_before_a_delivery_is_the_same_knock_after_it_on_the_rings_where_it_has_come_and_both_ends_read_alike

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open Astra.HeldPairDeletion (relativeDistinction nextDraw mixed)

def allRings (n : ℕ) : Fin n → Bool := fun _ => true

def proper {n : ℕ} (S : Fin n → Bool) := (∃ i,S i=false) ∧ ∃ i,S i=true

def leftTwo (i : Fin 4) := decide (i.val < 2)

end Astra.DeliveredKnock
