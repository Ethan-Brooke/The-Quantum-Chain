/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_TheScheduleForNativeRelayOnAFixedFlight
title: Schedule in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Schedule157.lean and its original source and build records.
statement: The operations of the original word grammar that can change the traveling field. The resolved tick axis matters even when two words come from different contexts.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid (JField madeF madePairF tickFirst tickSecond)

namespace Seeker.Schedule157

/-- The operations of the original word grammar that can change the traveling field.
The resolved tick axis matters even when two words come from different contexts. -/
inductive FieldAction where
  | way (first : Bool) (p : V3) (side : Bool)
  | pair (p : V3) (opposed : Bool)
  | firstTick (axis : Fin 3)
  | secondTick (axis : Fin 3)
  | turn

def applyAction (field : JField) : FieldAction → JField
  | .way first p side => madeF first p side field
  | .pair p opposed => madePairF p opposed field
  | .firstTick axis => tickFirst axis field
  | .secondTick axis => tickSecond axis field
  | .turn => turnField field

private def gridActions : {g h : GCtx} → APFPaper6.TiedGrid.Fr g h → List FieldAction
  | _, _, .rd _ _ _ _ => []
  | _, _, .rdPair _ _ _ => []
  | _, _, .mk _ first p side => [.way first p side]
  | _, _, .mkPair _ p opposed => [.pair p opposed]
  | _, _, .tick1 c => [.firstTick (c.1 + 1)]
  | _, _, .tick2 c => [.secondTick (c.2 + 1)]

def fragmentActions : {g h : Ctx} → Fr g h → List FieldAction
  | _, _, .grid _ f => gridActions f
  | _, _, .marks _ _ => []
  | _, _, .knockBoth _ => [.turn]

def actions : {g h : Ctx} → Word Fr g h → List FieldAction
  | _, _, .nil _ => []
  | _, _, .cons f rest => fragmentActions f ++ actions rest

end Seeker.Schedule157
