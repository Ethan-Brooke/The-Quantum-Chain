/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TwoWiresOfTheModulatorsContextOneDrawsTheCellAtTheOwnCellAndOneTurnsTheTwoOutputs
title: Two wires of the modulator's context: one draws the cell inside the mark at the place's own cell, and one turns the ring's two outputs a quarter without the feed-back
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 14:44 Pacific time: "consider this and proeed", with Sib's account of
 its matched reading of 14:42 pasted above it. A direction. No ruling. Targets T1 of THE ONE PLAN and Sib's
 message 016, items 4 and 5.
status: SUPPLIED definitions: two test wires, made to try two sentences against the world in word form.
 Neither is the modulator's own motion. No declared input is consumed.
statement: cellToOwnCell; turnOutputsWire.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings

set_option autoImplicit false
namespace APFMark.Words

open LawsOfForm
open APFMark.Inside (modulator)

/-- The wire that draws the cell inside the modulator's mark at the place's own cell, marks the cell
inside, and leaves the ring. After it the place's side reads what the cell inside read. -/
def cellToOwnCell : APFMark.Inside.Wire modulator.dims :=
  (fun _ => Expr.var 1, fun l =>
    match l.val with
    | 0 => Expr.cross Expr.blank
    | n => Expr.var (1 + n))

/-- The wire that turns the ring's two outputs a quarter with no feed-back: the first output is redrawn
as a cross over the second, the second as the first, and every other cell as it is. -/
def turnOutputsWire : APFMark.Inside.Wire modulator.dims :=
  (fun _ => Expr.var 0, fun l =>
    match l.val with
    | 4 => Expr.cross (Expr.var 9)
    | 8 => Expr.var 5
    | n => Expr.var (1 + n))

end APFMark.Words
