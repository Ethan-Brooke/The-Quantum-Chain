/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_TheTwoKnockOrdersAndTheTwoForwardCorners
title: Exchange one knock with one lap before either of the installed corner preparations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Exchange one knock with one lap before either of the installed corner preparations. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_order_can_reverse_at_the_same_original_writer_and_three_addresses
import Theorems.Thm_APFSeeker_at_the_executed_corner_only_the_immediate_internal_joint_is_stationary_and_both_fields_move
import Theorems.Thm_APFSeeker_the_fixed_corner_makes_and_rereads_the_delayed_answer_with_the_entire_four_key_history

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

def finishLaps (t : Bool) : W :=
  if t then (lap true).append (lap false) else Home263.loops

noncomputable def toCorner (m : Memory) (i t : Bool) : W :=
  ((cross m i).append clear).append (finishLaps t)

noncomputable def cornerPath (m : Memory) (i t : Bool) : W :=
  (toCorner m i t).append Coupling.trial

noncomputable def cornerTest (m : Memory) (i t : Bool) : W :=
  (toCorner m i t).append Fork240.readout

end Seeker.Order264
