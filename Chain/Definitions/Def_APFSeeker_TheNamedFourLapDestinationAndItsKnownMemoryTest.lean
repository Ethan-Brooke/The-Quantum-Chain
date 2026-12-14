/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_TheNamedFourLapDestinationAndItsKnownMemoryTest
title: The original four-lap destination and its fixed-memory phase control
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Original B06 grid and retained marks, Seeker 105 and 134, Paper 24 Supplement v1.5 and Paper 1 whole-word continuation.
statement: Names the original launch, the served finish, the unturned destination, the known-memory wire and both prefix words.
-/
import Theorems.Thm_APFSeeker_one_counted_four_lap_crossing_has_both_phase_responses_on_the_original_prepared_receiver
import Definitions.Def_APFSeeker_TheKnownMemoryTurnOfTrial091

set_option autoImplicit false
open APFPaper1.Continuation APFOne
open APFOne.TicksBeforePair (site)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room)
namespace Seeker.Destination135

noncomputable abbrev launch : Room := FirstPairRecord.start site false named83
noncomputable abbrev servedCut : Room := Match128.finished false named83
noncomputable abbrev base : Room := NativeFlight134.endRoom servedCut
abbrev baseWord := Match128.word.append NativeFlight134.flight
noncomputable abbrev mate : Room := Compensated105.turned base
noncomputable abbrev control := Compensated105.turnFixed base.2
noncomputable abbrev mateWord := baseWord.append control

end Seeker.Destination135
