/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_world_cuts_statements_for_link_geometry_and_receiver_execution
title: World cuts in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, WorldCuts142.lean and its original source and build records.
statement: Establishes world cuts results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_general_pickup_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_ribbon_surface_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_planar_core_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.WorldTrial142

open APFPaper1.Continuation APFPaper6 APFOne APFOne.Quarter Seeker.PlanarTrial142

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context reached flightRun carried physicalField served uniqueEnd)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup detector)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

theorem pickupRuns (L : LinksQ) (k : Fin 2) :
    runsQO pick (inlet (liftRoom L (served k))) := by
  change TwoWaysGrid.openFirstAt pickup false (reached 6 _).1.1.2
  rw [physicalField]
  exact GeneralPickup142.openPickup L

theorem middle (L : LinksQ) (k : Fin 2) :
    let z := liftRoom L (served k)
    Executes stepQO throughPickup z (mid z) := by
  intro z
  apply (executes_append stepQO _ _ _ _).mpr
  refine ⟨inlet z,flightRun 6 _,(executes_append stepQO _ _ _ _).mpr ?_⟩
  exact ⟨_,⟨_,⟨pickupRuns L k,rfl⟩,rfl⟩,flightRun 5 _⟩

theorem closes (L : LinksQ) (k : Fin 2) :
    let z := liftRoom L (served k)
    runsQO catchFr (mid z) ↔ Ribbon142.contrast L ≠ 0 := by
  intro z
  let m := inlet z
  change TwoWaysGrid.openFirstAt detector true (reached 5 (actQO pick m)).1.1.2 ↔ _
  rw [PlanarTrial142.innerField]
  have same : m.1.2.1 = L := congrArg Prod.fst (carried 6 z).2.2
  rw [same,Ribbon142.reads]
  exact and_iff_right (pickupRuns L k)

theorem scanReached (L : LinksQ) (k : Fin 2) (y : StQ gTwo) :
    let z := liftRoom L (served k)
    Executes stepQO scan z y ↔ Ribbon142.contrast L ≠ 0 ∧ y = terminal z := by
  intro z
  rw [scan,executes_append]
  constructor
  · rintro ⟨v,arrived,last⟩
    have atMid := uniqueEnd _ arrived (middle L k)
    subst v
    obtain ⟨opened,endEq⟩ := (closeIff _ _).mp last
    exact ⟨(closes L k).mp opened,endEq⟩
  · rintro ⟨h,eq⟩
    exact ⟨_,middle L k,(closeIff _ _).mpr ⟨(closes L k).mpr h,eq⟩⟩

end Seeker.WorldTrial142
