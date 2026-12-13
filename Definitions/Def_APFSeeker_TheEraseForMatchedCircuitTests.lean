/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheEraseForMatchedCircuitTests
title: Erase in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Erase151.lean and its original source and build records.
statement: Carry out the same physical updates, omitting all the proposed gate checks.
-/
import Theorems.Thm_APFSeeker_the_profile_statements_for_matched_circuit_tests

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch home)

open Seeker.Recognition150 (test SameWires)

open Seeker.Prepare150 (knocks reached)

open Seeker.Series150 (stage)

open Seeker.Split150 (feedback tick)

open Seeker.Trace150 (cut)

namespace Seeker.Erase151

/-- Carry out the same physical updates, omitting all the proposed gate checks. -/
def bare (k : Fin 2) : Nat → LocalWord
  | 0 => .single (feedback k)
  | i+1 => (bare k i).append (.single (tick k))

def rounds (k : Fin 2) : Nat → LocalWord
  | 0 => .nil _
  | r+1 => (rounds k r).append (bare k 5)

def bypass (k : Fin 2) (n : Fin 4) : LocalWord :=
  (Domain089.serveThenSettle89.append (knocks k n.val)).append (rounds k 4)

end Seeker.Erase151
