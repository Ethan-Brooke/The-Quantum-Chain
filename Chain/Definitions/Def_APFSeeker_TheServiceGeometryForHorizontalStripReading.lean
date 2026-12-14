/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 147
name: APFSeeker_TheServiceGeometryForHorizontalStripReading
title: Service geometry in the horizontal strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 147, ServiceGeometry147.lean and its original source and build records.
statement: Keep the aligned pattern except at one lower-left corner in each xy plane.
-/
import Theorems.Thm_APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_origin_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.ServiceGeometry147

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFPaper1.Continuation Seeker.Incidence139 Seeker.PlanarTrial142

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Pair083 (named83)

/-- Keep the aligned pattern except at one lower-left corner in each xy plane. -/
def omitted (x y : ℤ) : ZMod 4 :=
  if x = 0 ∧ y = 0 then 0 else Geometry142.pattern false x y

end Seeker.ServiceGeometry147
