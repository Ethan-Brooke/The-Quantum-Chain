/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_known_memory_turn_changes_the_field_at_the_reached_trial_cut
title: The original nonzero home reading changes on the named trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Trial 091's staged exact home reading and Seeker 105's compensated phase comparison.
status: Genuine field change at the reached cut of the prescribed original trial.
statement: The home reading turns by i and is different, so the compared fields differ.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_known_memory_wire_executes_the_native_turn_exactly_on_its_prescribed_memory
import Definitions.Def_APFSeeker_TheReachedCutsAndServingWordOfTrial091
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false

open APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Marks101 (source101)
open Seeker.Lineage092 (filterInput92)
open Seeker.Lineage091 (wholeHome91 homeFilter91 move91)
open Seeker.Pair083 (named83)

namespace Seeker.Compensated105

/-- The incoming reading at the turned cut is the genuine phase transform of the calibrated home joint. -/
theorem calibratedReading : filterInput92 (turned source101) = CornerScalar.joint (0,1) wholeHome91 := by
  have turn : (turned source101).1.2 = (act knock source101).1.2 := (Seeker.Whole099.fieldTurn99 _).symm
  have reading := congrArg (fun F => TwoWaysGrid.gainPair false
    (APFOne.LoadedInlet.fly (APFOne.LoadedInlet.fly F) site site)) turn
  change filterInput92 (turned source101) = filterInput92 (act knock source101) at reading
  exact reading.trans ((Seeker.Whole099.filterTurn99 _).trans
    (congrArg (CornerScalar.joint (0,1)) (homeFilter91 named83).1))

/-- The physical field at this named cut is different after the compensated turn. -/
theorem namedMoves : (turned source101).1.2 ≠ source101.1.2 := by
  intro e
  have reading := congrArg (fun F => TwoWaysGrid.gainPair false
    (APFOne.LoadedInlet.fly (APFOne.LoadedInlet.fly F) site site)) e
  change filterInput92 (turned source101) = filterInput92 source101 at reading
  exact (by decide +kernel : CornerScalar.joint (0,1) wholeHome91 ≠ wholeHome91)
    (calibratedReading.symm.trans (reading.trans (homeFilter91 named83).1))

end Seeker.Compensated105
