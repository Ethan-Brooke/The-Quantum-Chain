/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 745; research, record 196)
name: APFOne_ARunOfTheFirstWayRoundACubeAndBackAndTheSameRunWithOneHopMoreWhoseMakingDrawsAgainTheFirstHopsRecord
title: A run of the first way round a cube and back, and the same run with one hop more, whose making draws again the
 first hop's record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 16:24 Pacific: "Yes", to start on the grid's end (Auditor 173, step 2:
 separate the reached point from the complete room; give the exact map to place observations, prove that the motion
 descends, and that the selected end consumes only those observations). Built on the tied grid (APFPaper6.TiedGrid)
 and the hop words (row 1595).
status: SUPPLIED definitions; no claim.
statement: runC6 (six hops of the first way from the first context: with, with, with, against, against, against, so
 round a cube and back to the start); runC7 (the same with one hop more, with); oneUp (the place 0, 1, 0, one step
 along the second axis from the origin); recOne (the first way's record at oneUp on the second axis, side with, at
 the context after one tick of the first way: the record the first hop's making keeps).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TwoRunsOfSixHopsOfTheFirstWayFromTheOccupantOneRecordTheFirstKeepsAndTheSecondDoesNotAndAWordThatReadsIt

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6

namespace APFOne.Redraw

/-- 1. Six hops of the first way: with, with, with, against, against, against; round a cube and back. -/
def runC6 : List (Bool × Bool) :=
  [(true, true), (true, true), (true, true), (true, false), (true, false), (true, false)]

/-- 2. The same run with one hop more, with. -/
def runC7 : List (Bool × Bool) :=
  [(true, true), (true, true), (true, true), (true, false), (true, false), (true, false), (true, true)]

/-- 3. The place one step along the second axis from the origin. -/
def oneUp : V3 := ⟨0, 1, 0⟩

/-- 4. The record the first hop's making keeps: the first way's record at `oneUp`, on the second axis, side with. -/
def recOne : TiedGrid.Rc := TiedGrid.wayRec true (1, 0) oneUp true

end APFOne.Redraw
