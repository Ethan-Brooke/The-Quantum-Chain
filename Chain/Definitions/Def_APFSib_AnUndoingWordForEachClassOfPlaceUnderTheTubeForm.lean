/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_AnUndoingWordForEachClassOfPlaceUnderTheTubeForm
title: Under the tube form, an undoing word of one way for each of the four classes of place, the word for any place moved from its class, and its repeats
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 16:41 Pacific: "Proceed", after the builder's MSG_095 (16:32) proposed that this seat
 take K3's clause 14 at the tube form: whether some word undoes the loop word up to a real factor. This seat's file
 of 15:21 (the loop word of each class) and its script of 16:44 (a search over words of twelve ticks with one
 making partway). The builder's pass 249 (moveWord, vsub, classOf).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. tenTicks: nine ticks, then one along the second axis. twoTicks: one along the third axis, then one along the
    first. Ten and two make twelve, so a word with both ends in the context it began in.
 2. undoShape c m s: the making at c with the axis, ten ticks, the making at m on side s (with the axis when s is
    true), two ticks, and the making at c with the axis.
 3. undo00, undo10, undo01, undo11: the undoing word of each class, each through the place one step back along
    the first and third axes: from (0, 0, 0) through (-1, 0, -1) against the axis; from (1, 0, 0) through
    (0, 0, -1) with it; from (0, 1, 0) through (-1, 1, -1) with it; from (1, 1, 0) through (0, 1, -1) against it.
 4. undoClassWord c: the undoing word of the class whose first two coordinates are those of c taken modulo two.
 5. undoAt p: the undoing word of p's class, with every making moved from the class to p.
 6. undoPowAt p n: that word n times over.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ALoopWordForEachClassOfPlaceUnderTheTubeForm

set_option autoImplicit false
open APFPaper6.TurnRule3 APFOne.Mirror APFSib.Holonomy APFOne.TubeForm

namespace APFSib.TubeUndo

/-- 1. Ten ticks. -/
def tenTicks : List OneStep := nineTicks ++ [.tick 1]

/-- 1. Two ticks, along the third and first axes. -/
def twoTicks : List OneStep := [.tick 2, .tick 0]

/-- 2. The shape of an undoing word. -/
def undoShape (c m : V3) (s : Bool) : List OneStep :=
  [.make c true] ++ tenTicks ++ [.make m s] ++ twoTicks ++ [.make c true]

/-- 3. The undoing word of the class (0, 0). -/
def undo00 : List OneStep := undoShape ⟨0, 0, 0⟩ ⟨-1, 0, -1⟩ false
/-- 3. The undoing word of the class (1, 0). -/
def undo10 : List OneStep := undoShape ⟨1, 0, 0⟩ ⟨0, 0, -1⟩ true
/-- 3. The undoing word of the class (0, 1). -/
def undo01 : List OneStep := undoShape ⟨0, 1, 0⟩ ⟨-1, 1, -1⟩ true
/-- 3. The undoing word of the class (1, 1). -/
def undo11 : List OneStep := undoShape ⟨1, 1, 0⟩ ⟨0, 1, -1⟩ false

/-- 4. The undoing word of a class. -/
def undoClassWord (c : V3) : List OneStep :=
  if c.x % 2 = 0 then (if c.y % 2 = 0 then undo00 else undo01) else (if c.y % 2 = 0 then undo10 else undo11)

/-- 5. The undoing word for any place, moved from its class. -/
def undoAt (p : V3) : List OneStep := moveWord (vsub p (classOf p)) (undoClassWord (classOf p))

/-- 6. That word `n` times over. -/
def undoPowAt (p : V3) (n : ℕ) : List OneStep := (List.replicate n (undoAt p)).flatten

end APFSib.TubeUndo
