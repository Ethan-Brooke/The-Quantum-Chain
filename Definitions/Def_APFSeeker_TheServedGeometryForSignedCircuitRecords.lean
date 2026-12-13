/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheServedGeometryForSignedCircuitRecords
title: Served geometry in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ServedGeometry140.lean and its original source and build records.
statement: Defines served geometry data for signed circuit records, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_field_statements_for_signed_circuit_records

set_option autoImplicit false

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Incidence139 APFOne.TubesInSpace Seeker.TrialField140

namespace Seeker.ServedGeometry140

def room {c : Ctx} (x : StQ c) : St c := (x.1.1, x.2)

end Seeker.ServedGeometry140
