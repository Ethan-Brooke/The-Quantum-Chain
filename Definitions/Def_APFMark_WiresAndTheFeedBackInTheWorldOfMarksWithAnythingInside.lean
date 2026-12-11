/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside
title: Wires in the world of marks with anything inside: every cell, on the list and off it, redrawn at once from an expression in the cells; the feed-back, which redraws one cell off the list as what else is drawn at a place; a count of the steps of a run that change a side; and two contexts, one place with one cell inside its mark, and that place with Spencer-Brown's ring of eight cells off the list
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's "Yes" of 2026-11-26, 08:56 Pacific time, to this seat's question "Shall I bring the
 wires of pass 200 into this world next, so the feed-back the wave needs is a process in it and its
 record can be counted?" A direction. No ruling.
 CONSULTED FIRST. Def_APFMark_PlacesThatReadOneAnotherAndTheSidesAProcessCanChange (this seat's, pass
 200): Wire, drawOn, runWire, ringWire and canChange there are for a row of places with nothing inside;
 the definitions here are theirs for states with cells off the list and sides that read inside marks.
 Def_APFMark_SpencerBrownsModulatorDrawnOnARowOfNinePlaces (pass 199) and Def_APFMark_WhatIsDoneOffThe
 ListAndTheModulatorWithItsSideOnTheList (pass 201). Def_LawsOfForm_Modulator (the archive's eightStep
 and settle) and Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee (the side and ring).
 Def_APFMark_TheWorldOfMarksWithAnythingInside (pass 203).
status: SUPPLIED. Every item is supplied data of a world and a TYPING CHOICE of this seat; none is
 ruled. Supplied in particular: that a process may redraw a cell from what the cells read; that the
 feed-back redraws the cell inside a mark as what the mark reads; which cell the ring takes as its
 input (the cell inside the mark, or the side). A wire is a process and NOT a protocol unless it is the
 wire of one.
statement: definitions only, and no claim.
contents: Wire, drawCell, runWire, prWire, feedBack, feedSide, canChangeSide, sideChanges, oneMark,
 modulator, ringWireIn, cellIn, sideIn, knockIn, readsCell, readsSide.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithAnythingInside
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm
open APFMark.Places (Row Proc)

/-- A wire: for each cell, on the list and off it, an expression in the cells. Variable `n` stands for
listed cell `n` while `n` is below the number of listed cells, and after that for a cell off the list. -/
abbrev Wire (dims : Nat × Nat) : Type := (Fin (dims.1 + 1) → Expr) × (Fin (dims.2 + 1) → Expr)

/-- An expression drawn on a state: each variable is replaced by what the state has at that cell. A
variable beyond the cells draws nothing. -/
def drawCell (dims : Nat × Nat) (z : APFMark.Listed.St dims) : Expr → Form
  | .blank => Form.blank
  | .var n => if h : n < dims.1 + 1 then z.1 ⟨n, h⟩
      else if h' : n - (dims.1 + 1) < dims.2 + 1 then z.2 ⟨n - (dims.1 + 1), h'⟩ else Form.blank
  | .cross a => Form.cross (drawCell dims z a)
  | .beside a b => Form.beside (drawCell dims z a) (drawCell dims z b)

/-- A wire run on a state: every cell is redrawn at once from the state as it was. -/
def runWire (dims : Nat × Nat) (w : Wire dims) (z : APFMark.Listed.St dims) : APFMark.Listed.St dims :=
  (fun i => drawCell dims z (w.1 i), fun j => drawCell dims z (w.2 j))

/-- The wire of the protocol of a row: at each place's own cell the arrangement is set beside what is
there; off the list every cell is redrawn as it is. -/
def prWire (dims : Nat × Nat) (a : Row dims.1) : Wire dims :=
  (fun i => .beside (embed (a i)) (.var i.val), fun j => .var (dims.1 + 1 + j.val))

/-- The feed-back of a place into a cell off the list: that cell is redrawn as what else is drawn at the
place, and every other cell as it is. -/
def feedBack (g : Ctx) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) : Wire g.dims :=
  (fun k => .var k.val, fun l => if l = j then g.content i else .var (g.dims.1 + 1 + l.val))

/-- The side of a place fed back into a cell off the list: that cell is redrawn as the place's own cell
set beside what else is drawn there, and every other cell as it is. -/
def feedSide (g : Ctx) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) : Wire g.dims :=
  (fun k => .var k.val,
    fun l => if l = j then .beside (.var i.val) (g.content i) else .var (g.dims.1 + 1 + l.val))

/-- The sides a way of redrawing states can change: the places whose side, from some state, it leaves
other than it found it. -/
def canChangeSide (g : Ctx) (f : St g → St g) : Set (Fin (g.dims.1 + 1)) :=
  {i | ∃ z, sideAt g.dims g.content i (f z) ≠ sideAt g.dims g.content i z}

/-- How many of the first `n` steps of a run change the side of a place. -/
def sideChanges (g : Ctx) (i : Fin (g.dims.1 + 1)) (f : St g → St g) (z : St g) : Nat → Nat
  | 0 => 0
  | n + 1 => sideChanges g i f z n +
      (if sideAt g.dims g.content i (f^[n + 1] z) = sideAt g.dims g.content i (f^[n] z) then 0 else 1)

/-- One place, and drawn at it a mark with one cell off the list inside. -/
def oneMark : Ctx where
  dims := (0, 0)
  content := fun _ => Expr.cross (Expr.var 1)
  free := fun v => by
    cases h : v 0
    · exact ⟨((fun _ => Form.blank, fun _ => marked) : APFMark.Listed.St (0, 0)), fun i => by
        fin_cases i
        exact h.symm⟩
    · exact ⟨((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Listed.St (0, 0)), fun i => by
        fin_cases i
        exact h.symm⟩

/-- The modulator's context: one place, with a mark drawn at it that has cell 1 inside; cell 1 and the
eight cells 2 to 9 of the ring are off the list. No place reads the ring. -/
def modulator : Ctx where
  dims := (0, 8)
  content := fun _ => Expr.cross (Expr.var 1)
  free := fun v => by
    cases h : v 0
    · exact ⟨((fun _ => Form.blank, fun _ => marked) : APFMark.Listed.St (0, 8)), fun i => by
        fin_cases i
        exact h.symm⟩
    · exact ⟨((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Listed.St (0, 8)), fun i => by
        fin_cases i
        exact h.symm⟩

/-- One step of Spencer-Brown's ring as a wire of the modulator's context: the place's own cell and the
cell inside its mark are redrawn as they are; each of cells 2 to 9 is redrawn as a cross over two things
set side by side, line for line as the archive's `eightStep`, with the expression `a` as the input. -/
def ringWireIn (a : Expr) : Wire (0, 8) :=
  (fun _ => .var 0, fun j =>
    Fin.cases (motive := fun _ => Expr) (.var 1)
      (fun k => match k.val with
        | 0 => .cross (.beside a (.var 9))
        | 1 => .cross (.beside (.var 2) (.var 4))
        | 2 => .cross (.beside (.var 2) (.var 5))
        | 3 => .cross (.beside (.var 4) (.var 6))
        | 4 => .cross (.beside a (.var 8))
        | 5 => .cross (.beside (.var 6) (.var 5))
        | 6 => .cross (.beside (.var 3) (.var 9))
        | _ => .cross (.beside (.var 8) (.var 7))) j)

/-- The ring's input taken as the cell inside the mark. -/
def cellIn : Expr := .var 1

/-- The ring's input taken as the side of the place. -/
def sideIn : Expr := .beside (.var 0) (.cross (.var 1))

/-- A knock in the modulator's context: one step of the feed-back, then four steps of the ring. -/
def knockIn (a : Expr) (z : St modulator) : St modulator :=
  (runWire modulator.dims (ringWireIn a))^[4] (runWire modulator.dims (feedBack modulator 0 0) z)

/-- What a state of the modulator's context reads as, with the cell inside the mark as the ring's
input. -/
def readsCell (z : St modulator) : APFPaper5.K1.SideAndRing.St :=
  (value (z.2 0), fun k => value (z.2 k.succ))

/-- What a state of the modulator's context reads as, with the side as the ring's input. -/
def readsSide (z : St modulator) : APFPaper5.K1.SideAndRing.St :=
  (sideAt modulator.dims modulator.content 0 z, fun k => value (z.2 k.succ))

end APFMark.Inside
