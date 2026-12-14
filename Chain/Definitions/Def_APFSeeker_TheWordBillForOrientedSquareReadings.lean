/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheWordBillForOrientedSquareReadings
title: Word bill in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, WordBill143.lean and its original source and build records.
statement: Defines word bill data for oriented square readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_world_trial_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Word143

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flight flightRun flightCharge carried served uniqueEnd)

open Seeker.PlanarTrial142 (pick inlet pickKey pickAddr)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

def point : V3 := ⟨1,4,0⟩

def key (side : Bool) := TiedGrid.wayRec true (context 11).1 point side

def addr (side : Bool) : Rec gTwo := Sum.inl (key side)

def make (side : Bool) : Fr (context 11) (context 11) := .grid _ (.mk _ true point side)

def read (side : Bool) : Fr (context 11) (context 11) := .grid _ (.rd _ true point side)

def throughPickup (k : Fin 2) : Word Fr gTwo gTwo :=
  ((Knock132.wholeWord k).append PlanarTrial142.firstFlight).append (.single pick)

def toCut (k : Fin 2) : Word Fr gTwo (context 11) := (throughPickup k).append (flight 11)

def close (side : Bool) : Word Fr (context 11) gTwo :=
  .cons (make side) (.cons (read side) (.single (tick 11)))

def full (k : Fin 2) (side : Bool) : Word Fr gTwo gTwo := (toCut k).append (close side)

def picked (s : StQ gTwo) := actQO pick (inlet s)

def cut (s : StQ gTwo) := reached 11 (picked s)

def closeState (x : StQ (context 11)) (side : Bool) : StQ gTwo :=
  actQO (tick 11) (actQO (make side) x)

def terminal (s : StQ gTwo) (side : Bool) : StQ gTwo := closeState (cut s) side

noncomputable def paid (side : Bool) := insert (addr side) (insert pickAddr keys)

end Seeker.Word143
