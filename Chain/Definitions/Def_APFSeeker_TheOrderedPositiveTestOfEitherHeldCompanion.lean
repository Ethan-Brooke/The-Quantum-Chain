/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_TheOrderedPositiveTestOfEitherHeldCompanion
title: A positive offer for either held sign in the original order of its two outputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: A positive offer for either held sign in the original order of its two outputs.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TheSingleWireSubstituteAndTheFieldTurnOnRawRooms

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

def pick (j : Fin 2) : Expr × Expr :=
  if j = 0 then (.var 6,.var 10) else (.var 15,.var 19)

def request (j : Fin 2) (a : Signs) : Expr :=
  .cross (.beside (if a.1 then .cross (pick j).1 else (pick j).1)
    (if a.2 then .cross (pick j).2 else (pick j).2))

def inspectWire (j : Fin 2) (a : Signs) : Wire twoModulators.dims :=
  (fun _ => request j a,fun i => .var (2+i.val))

def inspectSign (j : Fin 2) (a : Signs) : Word Fr gTwo gTwo :=
  .cons (.marks (0,0) (.wire twoModulators (inspectWire j a)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def inspected (j : Fin 2) (a : Signs) (s : Room) : Room :=
  (s.1,runWire twoModulators.dims (inspectWire j a) s.2)

end Seeker.Raw239
