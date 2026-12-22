/-
name: APFVoid_TwoHeldRingsADrawAndATurnBack
title: Two held rings, a draw and a turn back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 plain: rooms that are their own outputs. dataRing, cell, start: the second ring, its reading, and the room it starts in. back, deliver: the turn back, and the draw before it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_AllRingsSomeButNotAllAndFourRingsPlacedTwoAndTwo
import Theorems.Thm_APFVoid_a_knock_of_some_rings_but_not_all_never_becomes_a_knock_of_the_whole_context_through_any_delivery_and_one_paid_draw_tells_them_apart

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

namespace GuardExample

def plain : Made where
  X g := Outs (g+1)
  outs _ x := x
  act _ h x := h.act x
  acts _ _ _ := rfl
  every _ o := ⟨o,rfl⟩

def dataRing (i : Fin 2) := decide (i.val=1)

def cell : Rd 1 := (0,false)

def start : StM plain 1 := (fun p => dataRing p.1,∅)

def back : Hold 2 := ⟨1,dataRing,fun _ => false⟩

def deliver : Word Fr 1 1 := .cons (.draw cell) (.single (.hold back))

end GuardExample

end Astra.DeliveredKnock
