/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheRetainedClockForSignedCircuitRecords
title: Retained clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, RetainedClock140.lean and its original source and build records.
statement: Redirect each of the second ring's nine interior wires to the corresponding first-ring cell. Both own cells retain their original forms.
-/
import Theorems.Thm_APFSeeker_the_native_clock_statements_for_signed_circuit_records

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOriented

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFMark.Inside (twoModulators Wire runWire)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83)

open Seeker.Knock132 (after nativeWord)

open APFPaper5.K2.Record145 Seeker.NativeClock140

namespace Seeker.RetainedClock140

/-- Redirect each of the second ring's nine interior wires to the corresponding
first-ring cell. Both own cells retain their original forms. -/
def latch : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => .var (2 + (if j.val < 9 then j.val else j.val - 9)))

def copy (s : Room) : Room := (s.1,runWire twoModulators.dims latch s.2)

def capture : Word Fr gTwo gTwo := .single (.marks (0,0) (.wire twoModulators latch))

def history : Nat → Word Fr gTwo gTwo
  | 0 => serveThenSettle89.append capture
  | n+1 => (history n).append (nativeWord 0)

def room (s : Room) (n : Nat) : Room := cut 0 (copy s) n

def reading (r : Room) : Drawing (Bool × Bool) := once (way r 1) + once (way r 0)

def Cuts (C : NNReal) (hr : Respects C) (x s : Room) (n : Nat) : Prop :=
  Executes step (history n) x (room s n) ∧ charge (history n) = keys ∧
  Return.satisfies C hr (room s n) ∧ (∀ j, held (context89 (room s n).2 j)) ∧
  (room s n).2.1 = s.2.1

end Seeker.RetainedClock140
