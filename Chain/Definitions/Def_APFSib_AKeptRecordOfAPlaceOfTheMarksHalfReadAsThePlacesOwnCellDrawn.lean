/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_AKeptRecordOfAPlaceOfTheMarksHalfReadAsThePlacesOwnCellDrawn
title: In the marks half of the world of record, a kept record of a place read as the place's own cell drawn: the record allows exactly the states in which that cell is marked
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Amendment E, item E-S2 (taken by the author 2026-11-27 22:05 Pacific: "I take E"). The author's yes of
 2026-11-25 19:44 Pacific to "is a kept record a mark that stays drawn" (recorded in
 Def_APFMark_MarksDrawnAndArrangementsWithAHole). The builder's file of 2026-11-26 on the feed-back (Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_…), whose
 theorems read "held by its record" as the place's own cell marked.
status: SUPPLIED definition, a typing choice of this seat after that file's reading. Not ruled. Nothing is derived
 from the inputs.
statement: drawnAllows g r z: the record of the place r allows the state z exactly when z's own cell at r reads
 marked.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithAnythingInside

set_option autoImplicit false

namespace APFSib.MarksHalf

open LawsOfForm APFMark.Inside

/-- A kept record of a place allows the states in which the place's own cell is drawn. -/
abbrev drawnAllows (g : Ctx) : Fin (g.dims.1 + 1) → St g → Prop := fun r z => value (z.1 r) = true

end APFSib.MarksHalf
