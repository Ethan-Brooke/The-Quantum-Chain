/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_TheCountedTestForHeldRingAndOriginalService
title: Counted test in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, CountedTest138.lean and its original source and build records.
statement: Defines counted test data for held ring and original service, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_counted_source_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_the_read_at_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_the_shared_suffix_statements_for_held_ring_and_original_service

set_option autoImplicit false

open APFPaper1.Continuation APFOne

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Knock132 (after wholeWord)

open Seeker.Families090 (cellTest90 cellTestRuns90)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (Room keys)

namespace Seeker.CountedTest138

/-- The actual raw memory cells read by ring coordinates 3 and 7 in the two original places. -/
def cell (k : Fin 2) (which : Bool) : Fin 18 :=
  if k = 0 then (if which then 8 else 4) else (if which then 17 else 13)

def keptTaskAndFutures (C : NNReal) (hr : Respects C) (x : Room)
    (w : Word Fr gTwo gTwo) : Prop :=
  ∀ z, Executes step w x z → Seeker.Return.satisfies C hr z ∧
    ∀ {h : Ctx} (v : Word Fr gTwo h), InClass C gTwo x ⟨h,w.append v⟩ ↔
      (∃ y, Executes step v z y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo

end Seeker.CountedTest138
