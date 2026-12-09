/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_SpencerBrownsModulatorDrawnOnARowOfNinePlaces
title: Spencer-Brown's modulator drawn on a row of nine places of the world of several places: the ring step, settling and a knock as redrawings of arrangements, what a row reads as a side and a ring, and a row that reads as a given side and ring
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:00 Pacific time ("Yes, do that and let’s pull as much of our
 previous work into the world as we can on this pass…"). A direction. No ruling.
 CONSULTED FIRST. Def_LawsOfForm_Modulator (the archive's, carried byte for byte): eightStep, whose
 eight lines the ring step here follows line by line, and settle. Def_APFPaper5_K1_PutBackUpToAChange
 ThePerturbationsCannotSee (this seat's, pass 189): the side and the ring as two values and eight, and
 a knock on them. Def_APFMark_TheWorldOfSeveralPlaces (pass 197) for a row of places.
status: SUPPLIED. Every item is a TYPING CHOICE of this seat and none is ruled. Supplied: that the side
 is place 0 and the ring's eight marks are places 1 to 8; that a ring step redraws each of the eight as
 a cross over two arrangements set side by side, copied from the places the archive's step reads; that
 a knock crosses the side and redraws the ring four times. A ring step redraws a place from OTHER
 places, so it is not one of the world's processes, which work place by place; the theorem file proves
 that it is none.
statement: definitions only, and no claim.
contents: ringStepDrawn: one step of the ring, as drawn. settleDrawn: a number of such steps. knockDrawn:
 a knock on a row of nine places. sideAndRingOf: what a row reads as. rowReading: a row that reads as a
 given side and ring.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfSeveralPlaces
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm

/-- One step of the ring, as drawn: each of the eight marks is redrawn as a cross over two arrangements
set side by side. The eight lines follow the archive's `eightStep`. -/
def ringStepDrawn (a : Form) (s : Fin 8 → Form) : Fin 8 → Form := fun i =>
  match i.val with
  | 0 => Form.cross (Form.beside a (s 7))
  | 1 => Form.cross (Form.beside (s 0) (s 2))
  | 2 => Form.cross (Form.beside (s 0) (s 3))
  | 3 => Form.cross (Form.beside (s 2) (s 4))
  | 4 => Form.cross (Form.beside a (s 6))
  | 5 => Form.cross (Form.beside (s 4) (s 3))
  | 6 => Form.cross (Form.beside (s 1) (s 7))
  | _ => Form.cross (Form.beside (s 6) (s 5))

/-- A number of steps of the ring, as drawn, at one input. -/
def settleDrawn (a : Form) : Nat → (Fin 8 → Form) → Fin 8 → Form
  | 0, s => s
  | k + 1, s => ringStepDrawn a (settleDrawn a k s)

/-- A knock, as drawn on a row of nine places: the side at place 0 is crossed, and the ring at places 1
to 8 is redrawn four times with the crossed side as its input. -/
def knockDrawn (x : Row 8) : Row 8 := fun i =>
  Fin.cases (motive := fun _ => Form) (Form.cross (x 0))
    (settleDrawn (Form.cross (x 0)) 4 (fun j => x j.succ)) i

/-- What a row of nine places reads as: the value at place 0 as the side, and the values at places 1 to
8 as the ring. -/
def sideAndRingOf (x : Row 8) : APFPaper5.K1.SideAndRing.St :=
  (value (x 0), fun j => value (x j.succ))

/-- A row that reads as a given side and ring: one mark where it reads marked and nothing elsewhere. -/
def rowReading (z : APFPaper5.K1.SideAndRing.St) : Row 8 := fun i =>
  Fin.cases (motive := fun _ => Form) (if z.1 then marked else Form.blank)
    (fun j => if z.2 j then marked else Form.blank) i

end APFMark.Places
