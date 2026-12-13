/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_TheGateForNativeRelayOnAFixedFlight
title: Gate in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Gate157.lean and its original source and build records.
statement: Defines gate data for native relay on a fixed flight, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_signal_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_original_served_joint_admits_both_local_field_laps_and_requires_two_product_terms

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (Complete LocalWord launch)

open Seeker.Signal152 (loaded delivered)

namespace Seeker.Gate157

def port (offer : Bool) : Fin 8 := if offer then 1 else 0

def gated (n : Fin 4) (sender offer : Bool) : LocalWord :=
  (loaded n sender).append (Signal152.target (port offer))

def prepWord : Bool → LocalWord
  | false => .nil _
  | true => FieldLap130.lap true

def prepRoom : Bool → Room → Room
  | false, x => x
  | true, x => FieldLap130.afterLap true x

def setup (n : Fin 4) (sender offer extra : Bool) : LocalWord :=
  (gated n sender offer).append (prepWord extra)

end Seeker.Gate157
