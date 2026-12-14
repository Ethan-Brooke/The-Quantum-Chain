/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheEdgeTrialForLinkGeometryAndReceiverExecution
title: Edge trial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, EdgeTrial142.lean and its original source and build records.
statement: Defines edge trial data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.EdgeTrial142

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.TilingUnderH APFOccupant.LocalHalfTurn

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Pair083 (named83)

open Seeker.Trial142 (served)

open Seeker.PlanarTrial142 (paid terminal pickKey catchKey)

open APFOne.OccupiedFlight (charge)

def edge (L : LinksQ) : Prop := SameLoop (Rect616.planeTurns L 0) (0,2) (1,2)

end Seeker.EdgeTrial142
