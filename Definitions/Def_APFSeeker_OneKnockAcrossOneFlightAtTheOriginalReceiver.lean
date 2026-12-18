/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_OneKnockAcrossOneFlightAtTheOriginalReceiver
title: One first ring knock and one first way lap on the two sides of the same comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: One first ring knock and one first way lap on the two sides of the same comparison. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_focused_room_serves_and_writes_the_calculated_field
import Theorems.Thm_APFSeeker_the_serving_member_runs_after_the_earlier_probe_and_the_receiver_rereads_its_result
import Theorems.Thm_APFSeeker_the_timing_is_exactly_the_side_that_the_earlier_make_accepts
import Theorems.Thm_APFSeeker_any_selective_test_before_a_fresh_writer_keeps_an_extra_grid_entry_forever

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

/-- The immediate order owes the lap after the knock. The other has already taken it. -/
def cross (m : Memory) (i : Bool) : W :=
  ((lead m i).append (nativeWord 0)).append (pause (!i))

def meet (m : Memory) : Room := after 0 (arrive m false)

def rest : W := choose.append (twiceHere.append upper)

noncomputable def clear : W := rest.append Raw243.reset

noncomputable def toHome (m : Memory) (i : Bool) : W :=
  ((cross m i).append clear).append (lap false)

noncomputable def home (m : Memory) (i : Bool) : W :=
  (toHome m i).append Coupling.trial

/-- At the first knock boundary, two consecutive positive tests. -/
def sample (j : Bool) : W := .single (gate j)

def listen (i b j : Bool) : W :=
  ((onset.append (pause i)).append (watch b)).append (sample j)

def heard (m : Memory) (i : Bool) : Room := act (gate i) (arrive m i)

def turnBack : W := (lap true).append (lap false)

noncomputable def filtered (i b j : Bool) : W :=
  (((listen i b j).append remaining).append Raw243.reset).append turnBack

noncomputable def checked (i b j : Bool) : W :=
  ((filtered i b j).append Coupling.trial).append (ask j)

/-- Both histories reach the probe just after the knock and lap have both taken place. -/
noncomputable def lateStart (m : Memory) (i : Bool) : W :=
  (((cross m i).append (sample false)).append clear).append turnBack

noncomputable def lateRead (m : Memory) (i : Bool) : W :=
  ((lateStart m i).append Coupling.trial).append (ask false)

end Seeker.Order264
