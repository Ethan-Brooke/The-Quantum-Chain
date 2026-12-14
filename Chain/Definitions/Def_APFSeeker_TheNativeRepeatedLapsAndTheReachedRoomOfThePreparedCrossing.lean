/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_TheNativeRepeatedLapsAndTheReachedRoomOfThePreparedCrossing
title: The two native flight segments and their reached room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 24 Supplement v1.5, Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original trace and signed preparation 128.
statement: The native word executes at the reached finish, keeps the complete carried family, and uses the four addresses of the prepared service. Future suffixes are charged against all four.
-/
import Definitions.Def_APFSeeker_TheTwoSeparateClockLapsOnTheOriginalJointField

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne
open Seeker.Dispatch (Room)
open Seeker.FieldLap130 (lap afterLap)
namespace Seeker.NativeFlight134

def segment (side : Bool) : ℕ → Word Fr gTwo gTwo
  | 0 => .nil gTwo
  | n+1 => (segment side n).append (lap side)

def advance (side : Bool) : ℕ → Room → Room
  | 0, x => x
  | n+1, x => afterLap side (advance side n x)

def flight := (segment true 4).append (segment false 4)
def endRoom (x : Room) := advance false 4 (advance true 4 x)

abbrev number (p : ℤ × ℤ) : GaussianInt := ⟨p.1,p.2⟩

end Seeker.NativeFlight134
