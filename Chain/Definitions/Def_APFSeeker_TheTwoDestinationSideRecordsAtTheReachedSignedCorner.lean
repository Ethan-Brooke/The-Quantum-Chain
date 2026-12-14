/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_TheTwoDestinationSideRecordsAtTheReachedSignedCorner
title: The side pickups at the first port of the reached flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5, the original two-way grid, B06 service, and the reached field of flight 134.
statement: Two making-and-read words at fixed native sites and their reached rooms.
-/
import Theorems.Thm_APFSeeker_one_counted_four_lap_crossing_has_both_phase_responses_on_the_original_prepared_receiver
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Field134 (firstSite secondSite)
open Seeker.Pair083 (named83)
namespace Seeker.Capture135

abbrev priorWord (turn : Bool) :=
  (Match128.word.append (Knock370.word (if turn then 1 else 0))).append NativeFlight134.flight
noncomputable abbrev cut (turn : Bool) : Room :=
  NativeFlight134.endRoom ((act knock)^[if turn then 1 else 0] (Match128.finished false named83))

abbrev first := Close124.close firstSite false
abbrev second : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) false secondSite true)) (Record119.read secondSite)
abbrev middle (x : Room) := Close124.result firstSite false x
abbrev finish (x : Room) := Record119.written secondSite (middle x)
abbrev leftBit (x : Room) := x.1.1 (Close124.entry firstSite false)
abbrev rightBit (x : Room) := Record119.bit secondSite x
abbrev leftKey := Close124.key firstSite false
abbrev rightKey := Radius102.probeKey .first secondSite
noncomputable abbrev four := insert Match128.key keys
noncomputable abbrev five := insert leftKey four
noncomputable abbrev six := insert rightKey five

end Seeker.Capture135
