/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_ThePrepareForModulatorIdentification
title: Prepare in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Prepare150.lean and its original source and build records.
statement: Further original selected-place knocks used to choose a known starting phase.
-/
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_the_interface_statements_for_held_modulator_states

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOccupant.AnyRings APFOccupant.RingWords APFPaper5.K1.SideAndRing

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Knock132 (nativeWord after afterMem)

open Seeker.Interface149 (Phase input eight)

open Seeker.Return (satisfies)

namespace Seeker.Prepare150

/-- Further original selected-place knocks used to choose a known starting phase. -/
def knocks (k : Fin 2) : Nat → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => (knocks k n).append (nativeWord k)

def reached (k : Fin 2) : Nat → Room → Room
  | 0, s => s
  | n+1, s => after k (reached k n s)

def atPhase (k : Fin 2) (s : Room) (p : Phase) : Prop :=
  context89 s.2 k = (input p, eight p)

def nextPhase (p : Phase) : Nat → Phase
  | 0 => p
  | n+1 => nextPhase p n + 1

end Seeker.Prepare150
