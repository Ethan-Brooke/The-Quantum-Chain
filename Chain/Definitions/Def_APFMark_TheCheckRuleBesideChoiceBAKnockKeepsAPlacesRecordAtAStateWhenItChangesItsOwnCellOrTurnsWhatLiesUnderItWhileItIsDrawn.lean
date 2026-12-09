/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFMark_TheCheckRuleBesideChoiceBAKnockKeepsAPlacesRecordAtAStateWhenItChangesItsOwnCellOrTurnsWhatLiesUnderItWhileItIsDrawn
title: The check rule beside choice (b): at a state, a map of states keeps a place's record when it changes that
 place's own cell, or turns what lies under it while the place is drawn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 08:54 Pacific: "Good - proceed as advised", to this
 seat's next step: the check rule beside choice (b), with a knock's bill under a drawn mark. A direction; not a
 ruling. Choice (b) of 26 November (a wire keeps the record of each place whose side it can change) stays the
 rule of record (record 115); way (a) stays held (R3, 28 November; call 56). This rule is carried beside (b) as
 a check, as the tightened world is (R1). What it types, by the records on file: B06, "a protocol draws the
 distinction exactly when it keeps that record"; 17 November 11:41, a record pins its side, and turning over a
 side whose record is held releases or rewrites that record; record 112, an output's record is kept when it is
 drawn and not while it is only held; record 114, where a mark is drawn a knock that turns a held difference
 under it rewrites the mark's record. The context is Sib's (rows 394 and 395): two modulators with their four
 outputs on the list.
status: SUPPLIED, a check and not the rule of record: that the record a map keeps is said state by state; that
 drawing or undrawing a place's own cell keeps its record; that while a place is drawn, a change of the cell it
 reads when not drawn keeps its record. Not ruled as a rule: way (a) is held.
statement: definitions only, and no claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoModulatorsInOneContextWithTheirFourOutputsOnTheListEachAPlaceThatReadsItsOutputCellAndTheBuildersContextUnderneath
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFMark.TheCheckRule

open LawsOfForm

/-- The cell each of the six listed places reads while its own cell is blank: the cells inside the two marks,
and the four output cells. -/
def underCell : Fin 6 → Fin 18 := ![0, 9, 4, 8, 13, 17]

/-- What a map of states keeps at a state, under the check rule: the places whose own cell it changes there,
and the places drawn there whose cell underneath it changes. -/
def keptAt (f : APFMark.Listed.St (5, 17) → APFMark.Listed.St (5, 17)) (z : APFMark.Listed.St (5, 17)) :
    Set (Fin 6) :=
  {i | value ((f z).1 i) ≠ value (z.1 i) ∨
    (value (z.1 i) = true ∧ value ((f z).2 (underCell i)) ≠ value (z.2 (underCell i)))}

end APFMark.TheCheckRule
