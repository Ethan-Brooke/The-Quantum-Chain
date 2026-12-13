/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheFusedTraceForModulatorIdentification
title: Fused trace in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, FusedTrace150.lean and its original source and build records.
statement: Check the offered vector during the physical tick, with no calibrated cell in the word.
-/
import Theorems.Thm_APFSeeker_the_fused_tap_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_trace_statements_for_modulator_identification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Interface149 (Phase input eight)

open Seeker.Split150 (feedback tick)

open Seeker.Trace150 (LocalWord cut expected gates)

open Seeker.FusedTap150 (observe gateMask port)

namespace Seeker.FusedTrace150

/-- Check the offered vector during the physical tick, with no calibrated cell in the word. -/
def offered (k : Fin 2) (bits : Fin 8 → Bool) : LocalWord :=
  observe k (gateMask k bits) (gates.map (port k))

def trace (k : Fin 2) (p : Phase) : Nat → LocalWord
  | 0 => .single (feedback k)
  | n+1 => (trace k p n).append (offered k (expected p (n+1)))

end Seeker.FusedTrace150
