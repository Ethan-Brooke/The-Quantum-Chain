/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_TheFlatFirstTickAndItsTwoIncomingRows
title: The outgoing observation and field on the first tick of the next original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 24 Supplement v1.5 and original B06 repeated service 098, compared at the specified first-tick contact of 078.
statement: The first tick, the remaining serving word and the two incoming rows are fixed at their original spatial addresses.
-/
import Theorems.Thm_APFSeeker_repeated_original_services_retain_each_interior_cell_and_the_same_three_keys
import Theorems.Thm_APFSeeker_the_other_ways_closing_read_keeps_the_task_and_costs_one_more_address

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.TicksAsWords (ticksSecond)
open APFMark.Inside (twoModulators)
open Seeker.Repeat098
open Seeker.Contact (Memory)
open APFPaper6.TwoWays (Joint2 singlet cmul)
open APFPaper6.TwoWaysGrid (tickSecond onlyAtJ)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)
open Seeker.Derivation (sameWord)
open Seeker.Price086 (bill86)
open APFOne.OccupiedFlight (charge)
open APFOne.FirstPairRecord (start)

namespace Seeker.FlatEdge134

abbrev forward : Word Fr gTwo ((0,1),twoModulators) := ticksSecond twoModulators (0,0) 1
abbrev remaining : Word Fr ((0,1),twoModulators) gTwo :=
  (ticksSecond twoModulators (0,1) 5).append (writeServe site)

def output (j : Joint2) : GaussianInt := ⟨j.1.y+j.2.y,j.1.z+j.2.z⟩
def packet (v : ℤ × ℤ) : Joint2 :=
  (⟨0,0,v.2,-v.1⟩,⟨0,0,-v.1,-v.2⟩)

abbrev cut (n : ℕ) (m : Memory) : St ((0,1),twoModulators) :=
  act (.grid twoModulators (.tick2 (0,0))) (end98 n m)

end Seeker.FlatEdge134
