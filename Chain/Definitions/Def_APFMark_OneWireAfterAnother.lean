/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_OneWireAfterAnother
title: One wire after another, as one wire; and the knock of the modulator as one wire
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 13:48 Pacific time: "proceed". A direction. No ruling. Target T1 of
 THE ONE PLAN: the knock as one process of the context.
status: SUPPLIED definitions on the wires of pass 204. No declared input is consumed.
statement: substExpr; thenWire; knockWire.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm

/-- An expression with the name of each cell replaced by what a wire draws at that cell. A name that
names no cell is replaced by the blank. -/
def substExpr (dims : Nat × Nat) (w : Wire dims) : Expr → Expr
  | .blank => .blank
  | .var n => if h : n < dims.1 + 1 then w.1 ⟨n, h⟩
      else if h' : n - (dims.1 + 1) < dims.2 + 1 then w.2 ⟨n - (dims.1 + 1), h'⟩ else .blank
  | .cross a => .cross (substExpr dims w a)
  | .beside a b => .beside (substExpr dims w a) (substExpr dims w b)

/-- One wire after another: first `w1`, then `w2`. -/
def thenWire (dims : Nat × Nat) (w1 w2 : Wire dims) : Wire dims :=
  (fun i => substExpr dims w1 (w2.1 i), fun j => substExpr dims w1 (w2.2 j))

/-- The knock of the modulator as one wire: the feed-back, then four steps of the ring wire. -/
def knockWire (a : Expr) : Wire modulator.dims :=
  thenWire modulator.dims (feedBack modulator 0 0)
    (thenWire modulator.dims (ringWireIn a)
      (thenWire modulator.dims (ringWireIn a)
        (thenWire modulator.dims (ringWireIn a) (ringWireIn a))))

end APFMark.Inside
