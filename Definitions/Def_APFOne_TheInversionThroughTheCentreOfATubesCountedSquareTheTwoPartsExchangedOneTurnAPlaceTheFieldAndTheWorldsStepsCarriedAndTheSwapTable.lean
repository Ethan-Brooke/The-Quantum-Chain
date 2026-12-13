/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 650; research, record 196)
name: APFOne_TheInversionThroughTheCentreOfATubesCountedSquareTheTwoPartsExchangedOneTurnAPlaceTheFieldAndTheWorldsStepsCarriedAndTheSwapTable
title: The inversion through the centre of the tube form's counted square at the origin; a number with its two parts
 exchanged; one turn a place; a field carried by the inversion; the world's steps carried by it; and the swap table
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 13:38 Pacific: "650", on the open item "pass 650 (deferred by record
 194)" of MSG builder 378. Record 194 held Q1 (whether H allows this inversion) as (c) until pass 650 is typed and
 walked, and deferred pass 650. NOTE pass 649 found by script, not typed, that the inversion through the counted
 square's centre, (x, y, z) to (1 - x, 1 - y, -z), with the two parts exchanged and one turn a place, carries every
 word's run from the origin to (1, 1, 0) with the knock kept. Built on the world's own steps through links (row 486's
 runW), Sib's tick through links, and the tube form as pass 248 typed it (row 497).
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. invP p: the place (1 - x, 1 - y, -z). It reverses every axis and fixes the centre (1/2, 1/2, 0) of the counted
    square whose lower corner is the origin.
 2. swapN q: the number whose part with the axis is q's part against it, and whose part against the axis is q's
    part with it.
 3. tubeGauge p: x + y + z + floor((y + 1) / 2), read modulo four: one turn a place, and one more on each step
    along the second axis that arrives on an odd row.
 4. invF ψ: the field whose number at p is ψ's number at invP p, its parts exchanged, turned by tubeGauge p.
 5. invStep: a world step carried by the inversion. A tick stays a tick along its axis; the common knock stays
    the common knock; a making at q on side s goes to a making at invP q on the other side; the occupant's knock
    at q goes to its knock at invP q.
 6. swapW: the two by two table that exchanges the two entries.
note: Research row: not an installed count change (record 196). Whether H allows this inversion is record 194's Q1,
 held (c); nothing here answers it. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWordMadeUnitAtAPlaceTheThreeTablesMultipliedInEveryOrderEachWithItsOrdersSignAndTheQuarterTurnAsATable

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.TheHandOfAPlace

namespace APFOne.TheTubeInversion

/-- 1. The inversion through the centre of the counted square at the origin. -/
def invP (p : V3) : V3 := ⟨1 - p.x, 1 - p.y, -p.z⟩

/-- 2. A number with its two parts exchanged. -/
def swapN (q : Num4) : Num4 := ⟨q.y, q.z, q.r, q.x⟩

/-- 3. One turn a place, and one more on each step along the second axis onto an odd row. -/
def tubeGauge (p : V3) : ZMod 4 := ((p.x + p.y + p.z + (p.y + 1) / 2 : ℤ) : ZMod 4)

/-- 4. A field carried by the inversion. -/
def invF (ψ : V3 → Num4) : V3 → Num4 := fun p => iPow (tubeGauge p) (swapN (ψ (invP p)))

/-- 5. A world step carried by the inversion. -/
def invStep : WorldStep → WorldStep
  | .tick k => .tick k
  | .make q s => .make (invP q) (!s)
  | .knock => .knock
  | .knockAt q => .knockAt (invP q)

/-- 6. The table that exchanges the two entries. -/
def swapW : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

end APFOne.TheTubeInversion
