/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_TwoChoicesForEachHeldTurnAndTheThreeTickFieldReading
title: Two native commands for the same mark transition and the outward field component
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: Two native commands for the same mark transition and the outward field component.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_one_crossing_calibration_at_a_nonzero_held_input_decides_regrouping_at_the_original_price

set_option autoImplicit false

namespace Seeker.Dual238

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

def quarter : GaussianInt := ⟨0,1⟩

def firstBeat (e : Bool) : Word Fr gTwo gTwo :=
  if e then .cons (.knockBoth (0,0)) (.nil _)
  else (nativeWord 1).append (nativeWord 0)

def beat (e : Bool) (s : Room) : Room :=
  ((s.1.1,if e then APFOne.turnField s.1.2 else s.1.2),(after 0 (after 1 s)).2)

def press (j : Fin 2) (e : Bool) : Word Fr gTwo gTwo :=
  (((firstBeat e).append (nativeWord j)).append (nativeWord j)).append (nativeWord j)

def pressed (j : Fin 2) (e : Bool) (s : Room) : Room :=
  after j (after j (after j (beat e s)))

def pulses (j : Fin 2) (e : Bool) : ℕ → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => (pulses j e n).append (press j e)

def adjust (j : Fin 2) (e : Bool) (s : Room) : ℕ → Room
  | 0 => s
  | n+1 => pressed j e (adjust j e s n)

def clicks : Signs → ℕ
  | (false,false) => 0
  | (true,false) => 1
  | (true,true) => 2
  | (false,true) => 3

def dial (j : Fin 2) (e : Bool) (a : Signs) := pulses j e (clicks a)

def tuned (j : Fin 2) (e : Bool) (a : Signs) (s : Room) := adjust j e s (clicks a)

def sail : Word Fr gTwo gTwo := liftGrid twoModulators Seeker.Derivation.block

def sent (s : Room) : Room :=
  ((s.1.1,tickSecond 0 (tickSecond 2 (tickSecond 1 s.1.2))),s.2)

def amplitude (s : Room) : GaussianInt :=
  let q := (s.1.2 site ⟨1,1,1⟩).2
  ⟨q.r,q.x⟩

def depart (s : Room) := amplitude (sent s)

def initial (s : Room) : Prop := signAt s 0 = origin ∧ signAt s 1 = origin ∧
  depart s = (⟨0,4⟩ : GaussianInt)

def trip (k j : Fin 2) (a b : Signs) (e : Bool) : Word Fr gTwo gTwo :=
  ((dial j true a).append sail).append (dial k e b)

def harbor (j : Fin 2) (a : Signs) (s : Room) := sent (tuned j true a s)

def landed (k j : Fin 2) (a b : Signs) (e : Bool) (s : Room) :=
  tuned k e b (harbor j a s)

end Seeker.Dual238
