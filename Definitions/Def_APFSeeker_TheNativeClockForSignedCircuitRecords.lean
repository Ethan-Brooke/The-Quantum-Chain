/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheNativeClockForSignedCircuitRecords
title: Native clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, NativeClock140.lean and its original source and build records.
statement: A drawing indexed by the single ring's two actual cuts. This is a mathematical read of the history; it is not an installed accumulated state of the receiver.
-/
import Theorems.Thm_APFSeeker_the_shared_suffix_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_a_signed_second_clock_moment_cannot_be_written_by_a_word_of_raw_carries

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOriented

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83)

open Seeker.Knock132 (after nativeWord)

open APFPaper5.K2.Record145

namespace Seeker.NativeClock140

def way (s : Room) (k : Fin 2) : Bool × Bool :=
  ((context89 s.2 k).2 3, (context89 s.2 k).2 7)

def cut (k : Fin 2) (s : Room) : Nat → Room
  | 0 => s
  | n+1 => after k (cut k s n)

def history (k : Fin 2) : Nat → Word Fr gTwo gTwo
  | 0 => serveThenSettle89
  | n+1 => (history k n).append (nativeWord k)

def physical (C : NNReal) (hr : Respects C) (x s : Room) (k : Fin 2) (n : Nat) : Prop :=
  Executes step (history k n) x (cut k s n) ∧ charge (history k n) = keys ∧
  Return.satisfies C hr (cut k s n) ∧ (∀ j, held (context89 (cut k s n).2 j)) ∧
  (cut k s n).2.1 = s.2.1

/-- A drawing indexed by the single ring's two actual cuts. This is a mathematical
read of the history; it is not an installed accumulated state of the receiver. -/
def observed (s : Room) (k : Fin 2) (n : Nat) : Drawing (Bool × Bool) :=
  once (way s k) + once (way (cut k s n) k)

end Seeker.NativeClock140
