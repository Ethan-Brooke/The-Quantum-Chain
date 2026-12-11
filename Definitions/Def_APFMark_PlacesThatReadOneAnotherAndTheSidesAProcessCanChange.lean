/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_PlacesThatReadOneAnotherAndTheSidesAProcessCanChange
title: In the world of several places: a wire, which redraws each place from an expression in the places; what a wire draws on a row; the wire of a process that works place by place; the wire of a hold step of K1 and its three cases; the wire of Spencer-Brown's ring; what can follow with wires among it; the sides a way of redrawing rows can change, and those on a list of recorded places; and a wire that copies
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:28 Pacific time ("Yes, let’s keep going and bring as much of
 our other work in here as we can - keep an eye on the inputs, I want to know if some branch of our tree
 is not well defined. Also look for opportunities to prove a definition from existing machinery."), given
 to this seat's question "Shall I add places that read one another to the world, so the modulator becomes
 one of its processes, and check which forms still hold?" A direction. No ruling.
 CONSULTED FIRST. FOUNDATION_INPUTS revision 2026-11-20.2, read today: B06's current wording and the
 terms recorded for its last two sentences. Def_LawsOfForm_Algebra (the archive's, carried byte for
 byte): Expr, eval, embed, eMarked, which the wires here are made of. Def_APFPaper5_K1_PairParity,
 Def_APFPaper5_K1_Moves and Def_APFPaper5_K1_TurnOverAndExchange (this seat's): holdStep, quarterOn,
 turnOver, exchange. Def_APFMark_SpencerBrownsModulatorDrawnOnARowOfNinePlaces (pass 199).
status: SUPPLIED. Every item is a TYPING CHOICE of this seat and none is ruled. Supplied: that a place
 may be redrawn from other places; that a variable of the archive's expressions stands for a place;
 that what a way of redrawing rows can change is a candidate for the records it keeps. The inputs file
 records as open "What each fragment of a process keeps": it is not among the foundation's data.
statement: definitions only, and no claim.
contents: Wire, drawOn, runWire, readsOf, holeExpr, wireOf, holdWire, swapWire, crossWire, quarterWire,
 ringWire, followsWire, canChange, recordsOn, copyWire.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheCrossingInTheWorldOfSeveralPlaces
import Definitions.Def_LawsOfForm_Algebra
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm

/-- A wire: for each place, an expression in the places. Variable `n` of the archive's expressions
stands for place `n`. -/
abbrev Wire (g : Nat) : Type := Fin (g + 1) → Expr

/-- An expression drawn on a row: each variable is replaced by what the row has at that place. A
variable beyond the context draws nothing. -/
def drawOn (g : Nat) (x : Row g) : Expr → Form
  | .blank => Form.blank
  | .var n => if h : n < g + 1 then x ⟨n, h⟩ else Form.blank
  | .cross a => Form.cross (drawOn g x a)
  | .beside a b => Form.beside (drawOn g x a) (drawOn g x b)

/-- A wire run on a row: every place is redrawn at once from the row as it was. -/
def runWire (g : Nat) (w : Wire g) (x : Row g) : Row g := fun i => drawOn g x (w i)

/-- What a row reads, as an assignment for the archive's evaluation. -/
def readsOf (g : Nat) (x : Row g) : Nat → Bool :=
  fun n => if h : n < g + 1 then value (x ⟨n, h⟩) else false

/-- An arrangement with a hole, as an expression in one variable. -/
def holeExpr (n : Nat) : Hole → Expr
  | .here => .var n
  | .under c => .cross (holeExpr n c)
  | .before c b => .beside (holeExpr n c) (embed b)
  | .after b c => .beside (embed b) (holeExpr n c)

/-- The wire of a process that works place by place. -/
def wireOf (g : Nat) (c : Proc g) : Wire g := fun i => holeExpr i.val (c i)

/-- The wire of a hold step of K1: the places are rearranged by `sigma`, and those marked by `f` are
crossed. -/
def holdWire (g : Nat) (f : Fin (g + 1) → Bool) (sigma : Fin (g + 1) ≃ Fin (g + 1)) : Wire g :=
  fun j => if f j then .cross (.var (sigma j).val) else .var (sigma j).val

/-- The wire that exchanges two places. -/
def swapWire (g : Nat) (i k : Fin (g + 1)) : Wire g := holdWire g (fun _ => false) (Equiv.swap i k)

/-- The wire that crosses one place. -/
def crossWire (g : Nat) (i : Fin (g + 1)) : Wire g :=
  holdWire g (Function.update (fun _ => false) i true) (Equiv.refl _)

/-- The wire of the quarter turn of a pair of places: the first becomes the second crossed, and the
second becomes the first. -/
def quarterWire (g : Nat) (i k : Fin (g + 1)) : Wire g :=
  holdWire g (Function.update (fun _ => false) i true) (Equiv.swap i k)

/-- The wire of Spencer-Brown's ring on nine places: place 0, the side, is left; each of places 1 to 8
is redrawn as a cross over two places set side by side, line for line as the archive's `eightStep`. -/
def ringWire : Wire 8 := fun i =>
  Fin.cases (motive := fun _ => Expr) (.var 0)
    (fun j => match j.val with
      | 0 => .cross (.beside (.var 0) (.var 8))
      | 1 => .cross (.beside (.var 1) (.var 3))
      | 2 => .cross (.beside (.var 1) (.var 4))
      | 3 => .cross (.beside (.var 3) (.var 5))
      | 4 => .cross (.beside (.var 0) (.var 7))
      | 5 => .cross (.beside (.var 5) (.var 4))
      | 6 => .cross (.beside (.var 2) (.var 8))
      | _ => .cross (.beside (.var 7) (.var 6))) i

/-- What can follow a state, with wires among what can follow: a wire can follow when it leaves every
place marked. -/
def followsWire (g : Nat) (x : Row g) (w : Wire g) : Prop := ∀ i, value (runWire g w x i) = true

/-- The sides a way of redrawing rows can change: the places where, from some row, it leaves a side
other than the one it found. -/
def canChange (g : Nat) (f : Row g → Row g) : Set (Fin (g + 1)) :=
  {i | ∃ x, value (f x i) ≠ value (x i)}

/-- The same, on a list of recorded places. -/
def recordsOn (g : Nat) (L : Set (Fin (g + 1))) (f : Row g → Row g) : Set (Fin (g + 1)) :=
  canChange g f ∩ L

/-- A wire on two places that copies: at place 0 it sets a mark beside what is there, and at place 1
it sets what is at place 0 beside what is there. -/
def copyWire : Wire 1 := fun i =>
  Fin.cases (motive := fun _ => Expr) (.beside eMarked (.var 0)) (fun _ => .beside (.var 0) (.var 1)) i

end APFMark.Places
