/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_TheHomeColumnsAndTheFourDestinationReadings
title: The source columns and the four destination entries read in their original order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The source columns and the four destination entries read in their original order. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoMoreFirstWayLapsAtTheOriginalHome

set_option autoImplicit false

namespace Seeker.Home263

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

open APFOne.CornerScalar (num)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Fork240 (pos)

def combine (a b c d : ℤ) (x y : Num4) : Num4 :=
  let u := num (a,b) x
  let v := num (c,d) y
  ⟨u.r+v.r,u.x+v.x,u.y+v.y,u.z+v.z⟩

def view (s : Bool) (x : Joint2) := if s then (swapJ x).1 else (swapJ x).2
def column (s : Bool) (q : V3) (F : JField) : V3 → Num4 := fun p => view s (F p q)

def sectionAt (j : Joint2) (use : Bool) := if use then gainPair false j else j

def outputField (j : Joint2) := seed (4*j.1.z) (-4*j.1.y) (4*j.2.x) (-4*j.2.r)

/-- Four local entries in their original order. No physical gathering is assumed. -/
def collect (F : JField) : Joint2 :=
  let a := F (pos true) (pos true)
  let b := F (pos true) (pos false)
  let c := F (pos false) (pos true)
  let d := F (pos false) (pos false)
  (⟨a.1.r,a.1.x,b.1.y,b.1.z⟩,⟨c.2.r,c.2.x,d.2.y,d.2.z⟩)

end Seeker.Home263
