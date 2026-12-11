/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-02;
 not gated, not reviewed, not released, not a live node)
name: APFB07Target_TheWorldOfRecordAsBoundAtEachContextItsGridReadingsAndMarksPlacesEachWithItsOwnRecordPricedOneRecordEach
title: The world of record as bound, at each context: its candidate distinctions the tied grid's readings (the pair's sides among them) and the marks' places, each with its own record, each priced one record, with no link charge; at the one world and at the quarter-turn one world with its links forgotten
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The ruling record of 2026-12-02, call 80 (Sib's page call 7, "hold one pass; have what
 yes does to BW in the world of record typed first", as advised at 18:56). The one world's own source data:
 APFOne.gridSide, APFOne.marksSide, APFOne.Rec, APFOne.Reads (Def_APFOne_TheSourceDataOfTheOneWorld), its bill one
 per record kept (APFOne.calibration). The quarter-turn one world, which keeps the one world's records and bills and
 renames its distinctions one to one with the links forgotten (Def_APFOne_TheSourceDataAndDeclaredFormsOfTheQuarter
 TurnOneWorld). The tied grid as bound of 2026-11-28 (tiedAsBound), of which this is the whole world's form.
status: SUPPLIED names. "As bound" is the reading of "yes" to call 80: the pair's side is a distinction like any
 other, carried with its own record and priced by it, and no record is charged as a link.
statement: OneDn g: a candidate distinction of a context, a grid reading or a place of the marks. readOne g: how it
 reads a state. recOne g: its record. oneAsBound g C: the one world as bound at g, capacity C. quarterAsBound g C: the
 same at the quarter-turn one world, each reading taken with the links forgotten.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheTiedGridAsALinkedInterfaceTheWaysSidesAsMembersAndThePairsRecordAsTheLinkWhereBothWaysAreHeld
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld
import Definitions.Def_APFOne_TheSourceDataAndDeclaredFormsOfTheQuarterTurnOneWorld

set_option autoImplicit false

namespace APFB07Target

/-- 1. A candidate distinction of a context of the one world: a grid reading, or a place of the marks. -/
abbrev OneDn (g : APFOne.Ctx) : Type := APFPaper6.TiedGrid.Dn ⊕ Fin (g.2.dims.1 + 1)

/-- 2. How a candidate distinction reads a state of the one world. -/
def readOne (g : APFOne.Ctx) : OneDn g → APFOne.St g → Bool :=
  Sum.elim (APFOne.gridSide g) (APFOne.marksSide g)

/-- 3. The record of a candidate distinction: the grid reading's record, or the place's record. -/
def recOne (g : APFOne.Ctx) : OneDn g → APFOne.Rec g :=
  Sum.elim (fun d => Sum.inl (APFPaper6.TiedGrid.recOfDn g.1 d)) Sum.inr

/-- 4. The one world as bound at a context: each candidate distinction priced one record, no link charge. -/
abbrev oneAsBound (g : APFOne.Ctx) (C : ℕ) : LinkedInterface ℕ where
  State := APFOne.St g
  Dist := OneDn g
  read := readOne g
  eps := fun _ => 1
  floor := 1
  cap := C
  Target := APFOne.St g
  target := id
  link := fun _ => 0

/-- 5. The quarter-turn one world as bound at a context: the same, each reading taken with the links forgotten. -/
abbrev quarterAsBound (g : APFOne.Ctx) (C : ℕ) : LinkedInterface ℕ where
  State := APFOne.Quarter.StQ g
  Dist := OneDn g
  read := fun d x => readOne g d (APFOne.Quarter.forgetQ x)
  eps := fun _ => 1
  floor := 1
  cap := C
  Target := APFOne.Quarter.StQ g
  target := id
  link := fun _ => 0

end APFB07Target
