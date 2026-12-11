/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_TwoModulatorsInOneContextWithTheirFourOutputsOnTheListEachAPlaceThatReadsItsOutputCellAndTheBuildersContextUnderneath
title: Two modulators in one context with their four outputs on the list: each output a place that reads its
 output cell; and the builder's context of two modulators underneath
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 23:20 Pacific: "Proceed", to this seat's next step
 of 22:36: to try to get the sentence "an output is party to no record but its own" by math, by putting the
 modulator's two outputs on the list in the builder's world of marks. A direction; not a ruling. The world is
 the builder's Def_APFMark_TheWorldOfMarksWithAnythingInside (2026-11-26) and its context twoModulators
 (Def_APFMark_TwoModulatorsInOneContext), used as they are. Rulings this context types, by the builder's
 records: record 109, call 1 (a place's own distinctions are its two outputs) and call 8 (the context of marks
 at a point is two modulators); record 112, call 16 (each output has a record of its own, kept when the output
 is drawn and not while it is only held).
status: SUPPLIED. A TYPING CHOICE of this seat; none of it is ruled as typed. Supplied in particular: that an
 output is on the list as a place with nothing at its own cell and the output's cell drawn inside it, so that
 its side reads the output while its own cell is unmarked, and a protocol draws it by keeping a mark at its
 own cell; which cells are the outputs (cells 4 and 8 off the list for the first modulator and 13 and 17 for
 the second, as the builder's readsCell, firstOf and secondOf have them). The cells off the list and the two
 marks are the builder's twoModulators, unchanged. That every combination of the six sides is held is proved
 in the context's own field. No declared input is consumed.
statement: definitions only, and no claim.
contents: heldState v: a state with nothing at any own cell at which the six sides read v. listedContent:
 what is drawn inside each of the six places. twoModulatorsWithOutputsListed: the context. underneath z: the
 state of the builder's twoModulators under a state of this context. outputDist k: the distinction of the
 k-th output's place. firstRingStepListed: one step of the first modulator's ring as a wire of this context,
 the builder's wire with its cells renumbered.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFMark_TwoModulatorsInOneContext

set_option autoImplicit false

namespace APFSib.OutputsOnTheList

open LawsOfForm APFMark.Inside

/-- A state with nothing at any own cell at which the six sides read `v`: the cell inside each mark is
unmarked exactly when that mark's side is to read marked, and each output cell is marked exactly when its
place is to read marked. -/
def heldState (v : Fin 6 → Bool) : APFMark.Listed.St (5, 17) :=
  (fun _ => Form.blank,
   fun j => normal (if j.val = 0 then !(v 0) else if j.val = 9 then !(v 1) else if j.val = 4 then v 2
     else if j.val = 8 then v 3 else if j.val = 13 then v 4 else if j.val = 17 then v 5 else false))

/-- What is drawn inside each of the six places. Places 0 and 1: a mark with the cell inside it, as in the
builder's `twoModulators`. Places 2 and 3: the first modulator's two output cells. Places 4 and 5: the
second's. A variable from 6 on stands for a cell off the list. -/
def listedContent (i : Fin 6) : Expr :=
  if i.val = 0 then Expr.cross (Expr.var 6) else if i.val = 1 then Expr.cross (Expr.var 15)
  else if i.val = 2 then Expr.var 10 else if i.val = 3 then Expr.var 14
  else if i.val = 4 then Expr.var 19 else Expr.var 23

/-- Two modulators in one context with their four outputs on the list. -/
def twoModulatorsWithOutputsListed : Ctx where
  dims := (5, 17)
  content := listedContent
  free := fun v => ⟨heldState v, fun i => by
    fin_cases i
    · cases h : v 0 <;> simp [sideAt, cellReads, heldState, listedContent, eval, value, normal, marked, h]
    · cases h : v 1 <;> simp [sideAt, cellReads, heldState, listedContent, eval, value, normal, marked, h]
    · cases h : v 2 <;> simp [sideAt, cellReads, heldState, listedContent, eval, value, normal, marked, h]
    · cases h : v 3 <;> simp [sideAt, cellReads, heldState, listedContent, eval, value, normal, marked, h]
    · cases h : v 4 <;> simp [sideAt, cellReads, heldState, listedContent, eval, value, normal, marked, h]
    · cases h : v 5 <;> simp [sideAt, cellReads, heldState, listedContent, eval, value, normal, marked, h]⟩

/-- The state of the builder's `twoModulators` under a state of this context: its two listed cells and all
its cells off the list. -/
def underneath (z : APFMark.Listed.St (5, 17)) : APFMark.Listed.St (1, 17) :=
  (fun k => z.1 ⟨k.val, by omega⟩, z.2)

/-- The distinction of the `k`-th output's place: places 2 to 5. -/
def outputDist (k : Fin 4) : Dist twoModulatorsWithOutputsListed :=
  dd twoModulatorsWithOutputsListed (⟨k.val + 2, by omega⟩ : Fin 6)

/-- One step of the first modulator's ring as a wire of this context: the builder's `firstRingWire firstCellIn`
of `twoModulators`, line for line, with each cell off the list renumbered from variable `2 + n` to `6 + n`.
Every listed cell and every other cell off the list is redrawn as it is. -/
def firstRingStepListed : Wire (5, 17) :=
  (fun k => Expr.var k.val, fun l =>
    if l.val = 1 then Expr.cross (Expr.beside (Expr.var 6) (Expr.var 14))
    else if l.val = 2 then Expr.cross (Expr.beside (Expr.var 7) (Expr.var 9))
    else if l.val = 3 then Expr.cross (Expr.beside (Expr.var 7) (Expr.var 10))
    else if l.val = 4 then Expr.cross (Expr.beside (Expr.var 9) (Expr.var 11))
    else if l.val = 5 then Expr.cross (Expr.beside (Expr.var 6) (Expr.var 13))
    else if l.val = 6 then Expr.cross (Expr.beside (Expr.var 11) (Expr.var 10))
    else if l.val = 7 then Expr.cross (Expr.beside (Expr.var 8) (Expr.var 14))
    else if l.val = 8 then Expr.cross (Expr.beside (Expr.var 13) (Expr.var 12))
    else Expr.var (6 + l.val))

end APFSib.OutputsOnTheList
