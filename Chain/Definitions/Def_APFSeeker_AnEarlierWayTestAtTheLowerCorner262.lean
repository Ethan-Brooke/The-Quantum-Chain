/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_AnEarlierWayTestAtTheLowerCorner262
title: A separate way test and its actual return to the original serving word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: A separate way test and its actual return to the original serving word. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_pair_write_has_already_spent_exactly_the_three_original_keys
import Theorems.Thm_APFSeeker_any_executed_word_ending_in_the_designated_occupant_only_uses_the_original_keys
import Theorems.Thm_APFSeeker_the_original_family_and_every_spent_prefix_survive_the_two_directions_experiment
import Theorems.Thm_APFSeeker_the_actual_focused_room_serves_and_writes_the_calculated_field
import Theorems.Thm_APFSeeker_the_admitted_offer_keeps_the_spent_union_and_the_original_service
import Theorems.Thm_APFSeeker_even_different_words_from_a_common_grid_can_only_supply_one_ratio_at_the_inlet

set_option autoImplicit false

namespace Seeker.Probe262

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4)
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

def gate (b : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) true bottom b)
def ask (b : Bool) : W := .single (.grid _ (.rd (0,0) true bottom b))
def address (b : Bool) := TiedGrid.wayRec true (0,0) bottom b
def probeKey (b : Bool) : Rec gTwo := .inl (address b)
noncomputable def spent (b : Bool) := insert (probeKey b) keys

def lapOne (F : JField) := tickFirst 0 (tickFirst 2 (tickFirst 1 F))
def prepared (m : Memory) (i : Bool) := packetAt (gainFor m i) i

/-- The lower row after the three backward-directed spatial displacements. -/
def lowRow (j : Joint2) : Num4 :=
  ⟨-j.1.r - j.2.x,-j.1.x + j.2.r,-j.1.y - j.2.z,-j.1.z + j.2.y⟩

def turn (a : Num4) : Num4 := ⟨-a.x,a.r,-a.z,a.y⟩

def returned (i : Bool) (j : Joint2) : Joint2 :=
  (if i then j.1 else turn (lowRow j),zeroJ.2)

def input (m : Memory) (i : Bool) := returned i (prepared m (!i))

noncomputable def selected (m : Memory) (i : Bool) := act (gate i) (cleared m i)
noncomputable def backHome (m : Memory) (i : Bool) := afterLap true (selected m i)
noncomputable def start (m : Memory) (i : Bool) := afterLap false (backHome m i)

def moveBack (b : Bool) : W := .cons (gate b) ((lap true).append (lap false))
noncomputable def toStart (m : Memory) (i : Bool) := (toReset m i).append (moveBack i)
noncomputable def route (m : Memory) (i : Bool) := (toStart m i).append Coupling.trial
noncomputable def checked (m : Memory) (i : Bool) := (route m i).append (ask i)

noncomputable def attempt (read now side : Bool) : W :=
  let beginWord := Timing247.onset.append ((watch read).append (pause now))
  let head := (beginWord.append remaining).append Raw243.reset
  (((head.append (moveBack side)).append Coupling.trial).append (ask side))

end Seeker.Probe262
