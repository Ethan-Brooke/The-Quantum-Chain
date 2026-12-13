/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheOwnerTestForOriginalFieldAndJointReadings
title: Owner test in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, OwnerTest141.lean and its original source and build records.
statement: One and the same addressed make and read after either two-lap history.
-/
import Theorems.Thm_APFSeeker_the_two_occupant_knock_squares_cannot_both_induce_the_original_full_field_laps

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open APFPaper6.TwoWaysGrid (openAt JField zeroJ)

open APFOccupant.TwoOccupants (Joint knockA knockB knocks_square_to_minus_and_commute)

open Seeker.Dispatch (Room keys)

open Seeker.Match128 (finished)

open Seeker.Pair083 (named83)

open Seeker.Probe131 (returned returnWord)

open Seeker.Return (satisfies)

namespace Seeker.OwnerTest141

def dest : V3 := ⟨2,2,2⟩

def entry := TiedGrid.wayRec true (0,0) dest true

def addr : Rec gTwo := Sum.inl entry

/-- One and the same addressed make and read after either two-lap history. -/
def probe : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) true dest true)) (.single (.grid _ (.rd (0,0) true dest true)))

def finish (s : Room) : Room :=
  ((Function.update s.1.1 entry true,TwoWaysGrid.madeF true dest true s.1.2),s.2)

end Seeker.OwnerTest141
