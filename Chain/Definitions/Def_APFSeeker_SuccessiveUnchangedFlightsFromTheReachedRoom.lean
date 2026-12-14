/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_SuccessiveUnchangedFlightsFromTheReachedRoom
title: Successive native flights from the preceding finish
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Seeker 134 native full-room flight, Seeker 136 reached port and original service, Paper 24 Supplement v1.5 and the original whole-word key union.
statement: The counted word appends the same 24 native ticks at each step. The new start is the entire preceding room.
-/
import Definitions.Def_APFSeeker_TheNativeRepeatedLapsAndTheReachedRoomOfThePreparedCrossing

set_option autoImplicit false

open APFPaper1.Continuation APFOne
open Seeker.Dispatch (Room)
open Seeker.NativeFlight134 (flight endRoom)
namespace Seeker.Repeat137

def tail : ℕ → Word Fr gTwo gTwo
  | 0 => .nil gTwo
  | n+1 => (tail n).append flight

def room : ℕ → Room → Room
  | 0, x => x
  | n+1, x => endRoom (room n x)

end Seeker.Repeat137
