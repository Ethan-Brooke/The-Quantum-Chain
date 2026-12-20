/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_TwoMoreFirstWayLapsAtTheOriginalHome
title: The same extra first-way laps at the two arrival cuts with optional early pair making
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The same extra first-way laps at the two arrival cuts with optional early pair making. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_pair_write_has_already_spent_exactly_the_three_original_keys
import Theorems.Thm_APFSeeker_any_executed_word_ending_in_the_designated_occupant_only_uses_the_original_keys
import Theorems.Thm_APFSeeker_the_original_family_and_every_spent_prefix_survive_the_two_directions_experiment
import Theorems.Thm_APFSeeker_the_actual_focused_room_serves_and_writes_the_calculated_field
import Theorems.Thm_APFSeeker_the_admitted_offer_keeps_the_spent_union_and_the_original_service
import Theorems.Thm_APFSeeker_even_different_words_from_a_common_grid_can_only_supply_one_ratio_at_the_inlet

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

open Seeker.FieldLap130 (singleLap)
open APFOne.CornerScalar (num)

def lane (a b c d : ℤ) (p : V3) : Num4 :=
  if p = site then ⟨a,b,a,b⟩ else
  if p = bottom then ⟨c,d,0,0⟩ else
  if p = rightSource then ⟨-c,-d,0,0⟩ else ⟨0,0,0,0⟩

def runLane (early : Bool) (u : V3 → Num4) : Num4 :=
  singleLap (singleLap (if early then u else singleLap u)) site

def lapOne (F : JField) := tickFirst 0 (tickFirst 2 (tickFirst 1 F))
def extend (x : Room) := afterLap true (afterLap true x)
noncomputable def aim (m : Memory) (i : Bool) := afterLap false (extend (cleared m i))

def returnRows (i : Bool) (j : Joint2) : Joint2 :=
  if i then (num (0,-4) j.1,num (0,-4) j.1)
  else (num (-3,-6) j.1,num (-1,2) j.1)

def target (m : Memory) (i : Bool) : Joint2 :=
  returnRows i (packetAt (gainFor m i) i)

def home (m : Memory) (i : Bool) := CornerScalar.joint (8,0) (target m i)

def earlyWord (use : Bool) : W := if use then Write259.make else .nil gTwo
noncomputable def start (m : Memory) (i use : Bool) : Room :=
  if use then act (TurnWriter.writer site) (aim m i) else aim m i

def loops : W := ((lap true).append (lap true)).append (lap false)
noncomputable def before (use : Bool) : W := ((remaining.append Raw243.reset).append loops).append (earlyWord use)
noncomputable def toStart (m : Memory) (i use : Bool) := (Gate258.lead m i).append (before use)
noncomputable def route (m : Memory) (i use : Bool) := (toStart m i use).append Coupling.trial
noncomputable def testRoute (m : Memory) (i use : Bool) := (toStart m i use).append Fork240.readout

end Seeker.Home263
