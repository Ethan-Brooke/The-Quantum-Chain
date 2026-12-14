/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_TheArrivalForServiceAtTwoHomes
title: Arrival in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Arrival145.lean and its original source and build records.
statement: Defines arrival data for service at two homes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_owner_sites_statements_for_original_field_and_joint_readings
import Theorems.Thm_APFSeeker_the_original_served_joint_admits_both_local_field_laps_and_requires_two_product_terms

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord flatFinish)

open APFPaper6.TwoWaysGrid (tickFirst tickSecond)

namespace Seeker.TwoHomes145

def remote : V3 := ⟨0,0,2⟩

def fly : Word Fr gTwo gTwo :=
  (((lap true).append (lap true)).append (lap false)).append (lap false)

def arrived (r : Room) : Room :=
  afterLap false (afterLap false (afterLap true (afterLap true r)))

def midpoint : TwoWays.Joint2 := (⟨-8,0,0,0⟩,⟨0,0,8,0⟩)

def withField (r : Room) (f : TwoWaysGrid.JField) : Room := ((r.1.1,f),r.2)

def reference (r : Room) : Room := withField r
  (fun _ q => if q = site then midpoint else TwoWaysGrid.zeroJ)

def fLap (f : TwoWaysGrid.JField) := tickFirst 0 (tickFirst 2 (tickFirst 1 f))

def sLap (f : TwoWaysGrid.JField) := tickSecond 0 (tickSecond 2 (tickSecond 1 f))

end Seeker.TwoHomes145
