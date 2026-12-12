/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOne_AStepAndAWordMovedAlongTheGridAndEveryCountOfEveryWordAlikeOneCellOver
title: A step and a word moved along the grid, with a making and the occupant's knock taken to the moved place; and every count of every word alike one cell over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 06:08 Pacific, "A" (record 180): ruling A includes
 the order of the ring's reading, so the occupant's knock is the same quarter turn at every place. NOTE pass 599,
 section 2. Row 492 (the world's own steps). Row 497 (a place moved, the links read from moved places, one cell
 along the second axis, and the row a place reads from each unit start).
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. moveStep a: a tick and the common knock as they were; a making, and the occupant's knock, at the place moved
    by a.
 2. moveWord a l: the word l with each of its steps moved by a.
 3. CountsAlikeOneCellOver L: through the links L, for every word, every two places, either side and either unit
    start, the count read one cell along the second axis, of the word moved one cell, from the start one cell
    over, is the count read here. A count is the size squared of the complex number a side reads.
note: Statement 3 is a property of links, named so that a theorem can say which links have it. It is not a
 reading of H (record 135 (b)) and it is not ruled. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.TheHandOfAPlace

namespace APFOne.TheKnockTellsTheCell

/-- 1. A step moved by `a`. -/
def moveStep (a : V3) : WorldStep → WorldStep
  | .tick k => .tick k
  | .make q s => .make (shiftV q a) s
  | .knock => .knock
  | .knockAt q => .knockAt (shiftV q a)

/-- 2. A word moved by `a`, step by step. -/
def moveWord (a : V3) (l : List WorldStep) : List WorldStep := l.map (moveStep a)

/-- 3. Every count of every word alike one cell over. -/
def CountsAlikeOneCellOver (L : Fin 3 → V3 → ZMod 4) : Prop :=
  ∀ (l : List WorldStep) (p q : V3) (s : Bool) (j : Fin 2),
    Complex.normSq (readRow L (moveWord cellY l) (shiftV p cellY) (shiftV q cellY) s j) =
      Complex.normSq (readRow L l p q s j)

end APFOne.TheKnockTellsTheCell
