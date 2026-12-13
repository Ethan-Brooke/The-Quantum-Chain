/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_two_four_lap_routes_count_the_signed_crossing_before_any_output_is_read
title: Both four-lap outputs have a common signed way tally
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Original B06 two-way relay, original numN_parts, and Paper 24 Supplement v1.5.
statement: Enumerates each route and identifies both output gains with the original way number.
-/
import Definitions.Def_APFSeeker_ThePhaseCountsOfTheTwoFourLapRoutes

set_option autoImplicit false
namespace Seeker.RouteCount134
open APFOccupant.AnyRings

/- The lower row at (-2,2,0) and upper row at (4,2,2), before multiplying by any input. -/
theorem fourEntries :
    counts 1 3 2 true false = ⟨0,32,0,40⟩ ∧
    counts 1 3 2 true true = ⟨42,0,30,0⟩ ∧
    counts 4 3 3 false false = ⟨4,0,12,0⟩ ∧
    counts 4 3 3 false true = ⟨0,6,0,10⟩ := by decide +kernel

theorem bothPaths : census = ⟨560,528,592,624⟩ := by
  obtain ⟨a,b,c,d⟩ := fourEntries
  rw [census,a,b,c,d]
  rfl

theorem sourceCount :
    total census = (⟨-32,-96⟩ : GaussianInt) ∧
    residualFT census = 32 ∧ residualTT census = 64 ∧
    census.posR + census.posI + census.negR + census.negI = 2304 := by
  rw [bothPaths]
  decide +kernel

theorem otherEntries : counts 2 1 3 false false = ⟨28,0,20,0⟩ ∧
    counts 2 1 3 false true = ⟨0,22,0,26⟩ := by decide +kernel

theorem bothCensuses :
    otherCensus = ⟨1776,1712,1680,1744⟩ ∧
    total otherCensus = (⟨0,1⟩ : GaussianInt) * total census := by
  obtain ⟨a,b,_,_⟩ := fourEntries
  obtain ⟨c,d⟩ := otherEntries
  rw [otherCensus,a,b,c,d,bothPaths]
  decide +kernel

theorem originalWayNumber : numN (oriented census) 0 = total census := by
  obtain ⟨h,ft,tt,_⟩ := sourceCount
  obtain ⟨r,i⟩ := numN_parts (oriented census) 0
  apply Zsqrtd.ext
  · rw [r,h]
    simp [oriented, ft, tt]
  · rw [i,h]
    simp [oriented, ft, tt]

/-- One fixed, input-independent way count supplies both port coefficients. -/
theorem bothWayNumbers (input : GaussianInt) :
    total census * input = numN (oriented census) 0 * input ∧
    total otherCensus * input = numN (oriented census) 0 * (⟨0,1⟩ * input) := by
  rw [originalWayNumber, bothCensuses.2, mul_assoc, mul_left_comm]
  exact ⟨rfl,rfl⟩

end Seeker.RouteCount134
