/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheTrialForOrientedSquareReadings
title: Trial in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Trial143.lean and its original source and build records.
statement: The information retained in the entire book and the entire mark memory.
-/
import Theorems.Thm_APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_origin_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Trial143

open APFPaper1.Continuation APFOne APFOne.Quarter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Pair083 (named83)

open Trial142 (served context)

open TrialField140 (liftRoom)

open PlanarTrial142 (Flux terminal mid full paid throughPickup pickAddr pickKey catchKey)

noncomputable def launch (L : LinksQ) (b : Bool) := liftRoom L (start site b named83)

noncomputable def serviceEnd (L : LinksQ) (k : Fin 2) := liftRoom L (served k)

noncomputable def finish (L : LinksQ) (k : Fin 2) := terminal (serviceEnd L k)

/-- The information retained in the entire book and the entire mark memory. -/
def entries {g : Ctx} (x : StQ g) := (x.1.1.1,x.2)

end Seeker.Trial143
