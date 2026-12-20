/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_TheLowerWayContactBetweenTheEarlyChoiceAndTheOriginalService
title: The same lower way filter on both schedules and the positive corner test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: The same lower way filter on both schedules and the positive corner test. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_moving_one_home_make_to_the_finish_preserves_both_totals_and_the_entire_room

set_option autoImplicit false

namespace Seeker.Witness271

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (here reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Home263 (sectionAt toStart)
open Seeker.Fork240 (pos seed extra joined hit echo probe endRoom)
open Seeker.Write259 (make)
open Seeker.Past245 (W)

open Seeker.Pre128 (c1 t0 t1 t2)

def low (j : Joint2) : Num4 :=
  ⟨j.1.r+j.2.x,j.1.x-j.2.r,j.1.y+j.2.z,j.1.z-j.2.y⟩

def back (j : Joint2) : Joint2 := (num (0,-2) (low j), num (2,0) (low j))

def inlet (r : D) (e : Bool) := sectionAt (rows r true) e

def lower : Fr c1 c1 := .grid _ (.mk (1,0) true (pos false) false)
def slot := TiedGrid.wayRec true (1,0) (pos false) false

def carry : W := .cons t0 (.cons lower (.cons t1 (.cons t2 (lap true))))
def crossed (x : Room) := afterLap true (act t2 (act t1 (act lower (act t0 x))))
noncomputable def atGate (m : Memory) (e : Bool) := crossed (start m true e)

def stamp (z : Num4) (p : V3) : Joint2 :=
  if p = pos false then (zeroJ.1,z) else zeroJ

def pulse (a b : ℤ) (p : V3) : Num4 :=
  if p = pos false then ⟨0,0,a,b⟩ else ⟨0,0,0,0⟩

def lastFive (f : V3 → Num4) := FieldLap130.singleLap
  (MarkGrid.tickField 0 (MarkGrid.tickField 2 f))

def selected (j : Joint2) : JField := fun p q =>
  if q = site then stamp (low j) p else zeroJ

noncomputable def four : Finset (Rec gTwo) := insert (.inl slot) keys
noncomputable def five : Finset (Rec gTwo) := insert (.inl extra) four
noncomputable def launch (m : Memory) (e : Bool) := (toStart m true e).append carry
noncomputable def service (m : Memory) (e : Bool) := (launch m e).append Coupling.trial
noncomputable def checked (m : Memory) (e : Bool) := (launch m e).append Fork240.readout

noncomputable def matched (m : Memory) (e : Bool) :=
  (service m e).append (Home263.earlyWord (!e))
def next : W := Source241.query.append Fork240.close
def doneRoom (x : Room) := endRoom (act hit (joined x))

end Seeker.Witness271
