/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_TheSharedSuffixForHeldRingAndOriginalService
title: Shared suffix in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, SharedSuffix138.lean and its original source and build records.
statement: A successful whole history and its precise admission condition, after a three-key prefix.
-/
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_the_word_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

open APFPaper1.Continuation APFOne

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Dispatch (keys)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 (after wholeWord)

open Seeker.HeldGrid138 (OriginalRun ringValue)

namespace Seeker.SharedSuffix138

/-- A successful whole history and its precise admission condition, after a three-key prefix. -/
def Paid (C : NNReal) (x : Seeker.Dispatch.Room) {t : Ctx}
    (p : Word Fr gTwo gTwo) (u : Word Fr gTwo t) (y : St t) : Prop :=
  Executes step (p.append u) x y ∧ charge (p.append u) = keys ∪ charge u ∧
  (InClass C gTwo x ⟨t, p.append u⟩ ↔ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo)

end Seeker.SharedSuffix138
