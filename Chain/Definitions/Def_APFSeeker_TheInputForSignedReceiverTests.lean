/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheInputForSignedReceiverTests
title: Input in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Input161.lean and its original source and build records.
statement: Defines input data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_observation_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Input161

open APFPaper1.Continuation APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge)

open Seeker.Word160

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served context)

def pattern (flipped : Bool) : ℤ → ℤ → ZMod 4 :=
  if flipped then Tube143.pattern true else Global143.pattern false

def table (flipped : Bool) := Patterns139.links (pattern flipped)

noncomputable abbrev base (flipped : Bool) (k : Fin 2) := liftRoom (table flipped) (served k)

noncomputable abbrev startRoom (flipped b : Bool) := Observation160.launch (pattern flipped) b

noncomputable abbrev prewrite (flipped : Bool) (k : Fin 2) := Ledger160.sample .across (base flipped k)

noncomputable abbrev room (flipped : Bool) (k : Fin 2) := Ledger160.finish .across (base flipped k)

end Seeker.Input161
