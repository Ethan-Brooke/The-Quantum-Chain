/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_ALoopWordOfOneWayInTheOneWorldOfRecordAndWhatItDoesToThePartWithTheAxisAtTheOrigin
title: A loop word of one way in the one world of record: the making at the origin with the axis, nine ticks, the making at the place (-1, -1, -1) with the axis, three ticks, and the making at the origin with the axis; the loop word repeated; a way's number with both parts multiplied by 2 + i; and the axes of a list's ticks
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 12:42 Pacific: "This can be derived from existing work", of call 36. The builder's
 pass 246 (Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint:
 runThrough; witnessLinks 1, the one world of record at one link of count one). Paper 5's Technical Supplement
 v7.33, Q4: effective relative-loop holonomy, and the circle from one exact infinite-order gate with a bounded
 normalized orbit.
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. loopPlace: the place (-1, -1, -1).
 2. nineTicks and threeTicks: nine ticks and three ticks, along the second, third and first axes in turn. That is
    the order the one world's contexts give a way's ticks from its first context.
 3. loopWord: the making at the origin with the axis, nine ticks, the making at loopPlace with the axis, three
    ticks, and the making at the origin with the axis. It has twelve ticks, so it ends in the context it began in.
 4. loopPow n: the loop word n times over.
 5. twoPlusI q: a way's number with each of its two parts multiplied by 2 + i.
 6. axesOf l: the axes of the ticks of a list of one way's steps, in order.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFOne.Mirror

namespace APFSib.Holonomy

/-- 1. The place the loop turns at. -/
def loopPlace : V3 := ⟨-1, -1, -1⟩

/-- 2. Nine ticks, along the second, third and first axes in turn. -/
def nineTicks : List OneStep :=
  [.tick 1, .tick 2, .tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2, .tick 0]

/-- 2. Three ticks, along the second, third and first axes. -/
def threeTicks : List OneStep := [.tick 1, .tick 2, .tick 0]

/-- 3. The loop word. -/
def loopWord : List OneStep :=
  [.make ⟨0, 0, 0⟩ true] ++ nineTicks ++ [.make loopPlace true] ++ threeTicks ++ [.make ⟨0, 0, 0⟩ true]

/-- 4. The loop word `n` times over. -/
def loopPow (n : ℕ) : List OneStep := (List.replicate n loopWord).flatten

/-- 5. Both parts multiplied by `2 + i`. -/
def twoPlusI (q : Num4) : Num4 := ⟨2 * q.r - q.x, q.r + 2 * q.x, 2 * q.y - q.z, q.y + 2 * q.z⟩

/-- 6. The axes of a list's ticks, in order. -/
def axesOf (l : List OneStep) : List (Fin 3) :=
  l.filterMap fun s => match s with
    | .tick k => some k
    | _ => none

end APFSib.Holonomy
