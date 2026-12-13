/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheGlobalReadForOrientedSquareReadings
title: Global read in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, GlobalRead143.lean and its original source and build records.
statement: Defines global read data for oriented square readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_receiver_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_source_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_tube_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.GlobalRead143

open APFOne APFOne.Quarter APFPaper1.Continuation APFOne.TubesInSpace

open APFOne.OccupiedFlight (charge)

open Seeker.Trial143 (launch serviceEnd entries)

open Seeker.Trial142 (served)

open PlanarTrial142 (pickKey)

noncomputable def readings (b : Bool) (k : Fin 2) (neg : Bool) :=
  let L := Global143.links neg
  (Source143.observed L b k, entries (Word143.terminal (serviceEnd L k) false))

end Seeker.GlobalRead143
