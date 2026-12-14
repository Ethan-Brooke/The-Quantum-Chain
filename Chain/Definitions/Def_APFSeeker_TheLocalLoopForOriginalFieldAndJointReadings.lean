/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheLocalLoopForOriginalFieldAndJointReadings
title: Local loop in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, LocalLoop141.lean and its original source and build records.
statement: Original typed prefix plus allowance for a later typed suffix; the first link valuation is retained at the reached endpoint.
-/
import Theorems.Thm_APFSeeker_every_planar_pattern_has_a_closed_field_of_quarter_turn_links
import Theorems.Thm_APFSeeker_the_served_geometry_statements_for_signed_circuit_records
import Theorems.Thm_APFOccupant_with_one_turned_square_at_every_place_every_squares_corners_grouped_by_loop_are_kept_by_its_own_half_turn_just_where_the_world_is_a_tube_array

set_option autoImplicit false

namespace Seeker.LocalLoop141

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.TubesInSpace (closure)

open APFOne.TilingUnderH (K corner tubeArray the_tube_array_meets_K)

open APFOccupant.LocalHalfTurn

open APFOccupant.OneRound (shearedTiling)

open Seeker.Incidence139 (squareFlux)

open Seeker.TrialField140 (liftRoom)

open Seeker.ServedGeometry140 (room)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Domain089 (afterService89)

abbrev Plane := ℤ × ℤ

/-- The actual squares with nonzero xy flux in the height-zero section of
    the first way's supplied native links. -/
def turned (L : LinksQ) : Set Plane := {p | squareFlux L 2 (p.1,p.2,0) ≠ 0}

def reachedTurns (s : StQ gTwo) : Set Plane := turned s.1.2.1

/-- Original typed prefix plus allowance for a later typed suffix; the first
    link valuation is retained at the reached endpoint. -/
def serves (C : NNReal) (b : Bool) (k : Fin 2) (L : LinksQ) : Prop :=
  let x := start site b named83
  let z := Knock132.after k (afterService89 named83)
  let w := Knock132.wholeWord k
  Executes stepQO w (liftRoom L x) (liftRoom L z) ∧
    InClassQO C gTwo (liftRoom L x) ⟨gTwo,w⟩ ∧
    (∀ {h : Ctx} (v : Word Fr gTwo h),
       InClassQO C gTwo (liftRoom L x) ⟨h,w.append v⟩ ↔
         (∃ y, Executes stepQO v (liftRoom L z) y) ∧
         calibration gTwo (Dispatch.keys ∪ OccupiedFlight.charge v) ≤ cap C gTwo)

end Seeker.LocalLoop141
