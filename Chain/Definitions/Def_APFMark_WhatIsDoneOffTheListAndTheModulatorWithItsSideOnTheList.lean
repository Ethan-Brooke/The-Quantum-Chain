/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_WhatIsDoneOffTheListAndTheModulatorWithItsSideOnTheList
title: In the world with a list: a way of redrawing the places off the list; and Spencer-Brown's modulator with its side as the one listed place and its ring off the list: what such a state reads as, the ring settling on the side, a strike, and a protocol's answer
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:54 Pacific time ("Let’s do that and continue to use this
 opportunity to derive any inputs and definitions"). A direction. No ruling.
 CONSULTED FIRST. Def_APFMark_TheWorldWithAList (this pass). Def_APFMark_SpencerBrownsModulatorDrawnOn
 ARowOfNinePlaces (pass 199) for settleDrawn. Def_APFPaper5_K1_PutBackUpToAChangeThePerturbations
 CannotSee (pass 189) for the side and the ring as two values and eight.
status: SUPPLIED. Every item is a TYPING CHOICE of this seat and none is ruled. Supplied: that the ring
 is off the list and reads the side; that after a crossing of the side, and after a protocol's answer,
 the ring is redrawn four times with the side as its input. That the ring reads a listed place is a
 wire between a listed place and places off the list; nothing in the declared forms speaks of it.
statement: definitions only, and no claim.
contents: offList: the places off the list redrawn by any map, the listed places left. sideAndRingAt:
 what a state of the context with one listed place and eight off the list reads as. settleOff: the ring
 redrawn four times with the side as its input. strike: the side crossed, and the ring settles.
 answer: a protocol's answer at the side, and the ring settles.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldWithAList
import Definitions.Def_APFMark_SpencerBrownsModulatorDrawnOnARowOfNinePlaces

set_option autoImplicit false
namespace APFMark.Listed

open LawsOfForm
open APFMark.Places (Row Proc)

/-- The places off the list redrawn by any map; the listed places are left as drawn. -/
def offList (g : Nat × Nat) (f : Row g.2 → Row g.2) (z : St g) : St g := (z.1, f z.2)

/-- What a state of the context with one listed place and eight off the list reads as: the value at
the listed place as the side, and the values off the list as the ring. -/
def sideAndRingAt (z : St (0, 7)) : APFPaper5.K1.SideAndRing.St :=
  (value (z.1 0), fun j => value (z.2 j))

/-- The ring, off the list, redrawn four times with the side as its input. -/
def settleOff (z : St (0, 7)) : St (0, 7) := (z.1, APFMark.Places.settleDrawn (z.1 0) 4 z.2)

/-- A strike: the side is crossed, and the ring settles. -/
def strike (z : St (0, 7)) : St (0, 7) := settleOff (fun _ => Form.cross (z.1 0), z.2)

/-- A protocol's answer: the protocol is run at the side, and the ring settles. -/
def answer (p : {c : Pc (0, 7) // c ∈ protocols (0, 7)}) (z : St (0, 7)) : St (0, 7) :=
  settleOff (fun i => fill (p.val.1 i) (z.1 i), z.2)

end APFMark.Listed
