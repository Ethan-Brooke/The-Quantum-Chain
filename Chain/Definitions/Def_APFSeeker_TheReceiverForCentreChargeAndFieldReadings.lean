/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_TheReceiverForCentreChargeAndFieldReadings
title: Receiver in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, Receiver155.lean and its original source and build records.
statement: The physical field immediately before the twelfth tick in Route153.flight.
-/
import Theorems.Thm_APFSeeker_the_current_statements_for_centre_charge_and_field_readings
import Theorems.Thm_APFSeeker_the_frame_statements_for_local_frames_and_port_readings

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Signal152 (before)

open Seeker.Route153 (arrival)

open Seeker.Trial153 (toReceiver)

open Seeker.Receiver153 (listen)

open Seeker.TwoHomes145 (remote extra)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.FieldLap130 (afterLap)

open Seeker.Frame154 (present TrialFacts)

open Seeker.Current155 (incoming integrated wordTicks)

open APFPaper6.TwoWays (jweight)

namespace Seeker.Receiver155

/-- The physical field immediately before the twelfth tick in Route153.flight. -/
def beforeLast (k : Bool) (s : Room) : TwoWaysGrid.JField :=
  let x := afterLap false (afterLap (!k) (afterLap (!k) s))
  (act (TickOrbit101.tick .second) (act (TickOrbit101.tick .first) x)).1.2

def halves (j : TwoWays.Joint2) : ℤ × ℤ :=
  (j.1.r^2 + j.1.x^2 + (j.2.r^2 + j.2.x^2),
   j.1.y^2 + j.1.z^2 + (j.2.y^2 + j.2.z^2))

end Seeker.Receiver155
