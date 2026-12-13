/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheClockForFieldContributionsAndSourceChanges
title: Clock in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Clock158.lean and its original source and build records.
statement: The first lap is common. The second lap can run on either of the two ways.
-/
import Theorems.Thm_APFSeeker_the_result_statements_for_native_relay_on_a_fixed_flight

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFPaper6 APFOne.TurnWriter

open APFPaper6.TwoWaysGrid (gainPair zeroJ)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (Complete LocalWord)

open Seeker.Signal152 (delivered)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.NativeFlight134 (flight endRoom advance)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Clock158

/-- The first lap is common. The second lap can run on either of the two ways. -/
def preflight (secondOnFirst : Bool) : LocalWord := (lap true).append (lap secondOnFirst)

def cut (secondOnFirst : Bool) (s : Room) : Room := afterLap secondOnFirst (afterLap true s)

def arrival (secondOnFirst : Bool) (s : Room) : Room := endRoom (cut secondOnFirst s)

def blank (s : Room) : Room := ((s.1.1,fun _ _ => zeroJ),s.2)

end Seeker.Clock158
