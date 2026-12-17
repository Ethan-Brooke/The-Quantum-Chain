/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_TheSingleWireSubstituteAndTheFieldTurnOnRawRooms
title: One wire for both knocks and the words that use it in place of the coupled fragment
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: One wire for both knocks and the words that use it in place of the coupled fragment.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_bypass_and_the_product_have_exactly_the_same_future_admission_after_the_full_paid_history

set_option autoImplicit false

namespace Seeker.Raw239

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)
open Seeker.Dual238
open APFMark.Inside (knockFirstWire knockSecondWire knockFirst knockSecond)

def bothWire : Wire twoModulators.dims :=
  thenWire twoModulators.dims knockSecondWire knockFirstWire

def silent (a : GCtx) : Fr (a,twoModulators) (a,twoModulators) :=
  .marks a (.wire twoModulators bothWire)

def plain : {g h : Ctx} → Fr g h → Fr g h
  | _,_, .grid b f => .grid b f
  | _,_, .marks a f => .marks a f
  | _,_, .knockBoth a => silent a

def turns : {g h : Ctx} → Fr g h → ℕ
  | _,_, .knockBoth _ => 1
  | _,_, .grid _ _ => 0
  | _,_, .marks _ _ => 0

def substitute : {g h : Ctx} → Word Fr g h → Word Fr g h
  | _,_, .nil g => .nil g
  | _,_, .cons f u => .cons (plain f) (substitute u)

def countTurns : {g h : Ctx} → Word Fr g h → ℕ
  | _,_, .nil _ => 0
  | _,_, .cons f u => turns f + countTurns u

def stepsIn : {g h : Ctx} → Word Fr g h → ℕ
  | _,_, .nil _ => 0
  | _,_, .cons _ u => stepsIn u + 1

def rotate (g : Ctx) (s : St g) : St g := ((s.1.1,APFOne.turnField s.1.2),s.2)

def response (j : Fin 2) : Word Fr gTwo gTwo := press j true

def referenceAnswer (j : Fin 2) (s : Room) : GaussianInt :=
  amplitude s * star (offeredNumber s j)

def witnessAt (s : Room) := harbor 1 origin s

end Seeker.Raw239
