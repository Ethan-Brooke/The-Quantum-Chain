/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_TheHomeSideTagBeforeTheOriginalFourLapFlight
title: A physically written and reread side tag at the home of the original four-lap flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5, the original two-way grid, B06 service, and the reached field of flight 134.
statement: Either first-way side is selected by an original native make and read before flight, and the same key is read after flight.
-/
import Theorems.Thm_APFSeeker_one_counted_four_lap_crossing_has_both_phase_responses_on_the_original_prepared_receiver
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
namespace Seeker.SourceTag135

noncomputable abbrev home : Room := Match128.finished false named83
noncomputable abbrev tagged (s : Bool) : Room := Close124.result site s home
noncomputable abbrev atPort (s : Bool) : Room := NativeFlight134.endRoom (tagged s)
abbrev readBack (s : Bool) : Word Fr gTwo gTwo := .single (.grid _ (.rd (0,0) true site s))
abbrev word (s : Bool) := (((Match128.word.append (Close124.close site s)).append NativeFlight134.flight).append (readBack s))
noncomputable abbrev paid (s : Bool) := insert (Close124.key site s) (insert Match128.key keys)

end Seeker.SourceTag135
