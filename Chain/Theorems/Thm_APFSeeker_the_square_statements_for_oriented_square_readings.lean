/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_square_statements_for_oriented_square_readings
title: Square in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Square143.lean and its original source and build records.
statement: The signed phase difference in the five-tick circuit equals this one square's count.
-/
import Definitions.Def_APFSeeker_TheSquareForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Square143

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open Seeker.Incidence139

theorem active (neg : Bool) : pattern neg 0 2 + pattern neg 0 1 ≠ 0 := by
  cases neg <;> decide

/-- At any height this chosen horizontal face carries the chosen sign. -/
theorem square (neg : Bool) (z : ℤ) :
    squareFlux (links neg) 2 (0,2,z) = sign neg := by
  simp [links, Patterns139.prescribed, pattern]

/-- All oriented face counts agree off the single vertical column of horizontal faces. -/
theorem offColumn (n : Fin 3) (p : Place)
    (off : ¬(n = 2 ∧ p.1 = 0 ∧ p.2.1 = 2)) :
    squareFlux (links false) n p = squareFlux (links true) n p := by
  simp only [links, Patterns139.prescribed]
  by_cases hn : n = 2
  · have elsewhere : ¬(p.1 = 0 ∧ p.2.1 = 2) := fun h => off ⟨hn,h⟩
    simp [hn, pattern, elsewhere]
  · simp [hn]

theorem support (neg : Bool) (z : ℤ) :
    Rect616.planeTurns (links neg) z = tubeArray (0,0) := by
  change _ = Geometry142.shape false
  rw [← (Geometry142.realized false).2]
  ext ⟨x,y⟩
  change squareFlux (Patterns139.links (pattern neg)) 2 (x,y,z) ≠ 0 ↔
    squareFlux (Patterns139.links (Geometry142.pattern false)) 2 (x,y,0) ≠ 0
  simp only [Patterns139.prescribed]
  by_cases hit : x = 0 ∧ y = 2
  · obtain ⟨rfl,rfl⟩ := hit
    cases neg <;> decide
  · simp only [pattern, if_neg hit]

/-- Both controls meet the full tube support condition and hence the equal-flank premise. -/
theorem geometry (neg : Bool) :
    K3 (squareFlux (links neg)) ∧ closure (squareFlux (links neg)) ∧
    Spatial142.covered (links neg) ∧
    ∀ z : ℤ, Flank142.alike (Rect616.planeTurns (links neg) z) := by
  have cover (z : ℤ) : K (Rect616.planeTurns (links neg) z) := by
    rw [support]
    exact the_tube_array_meets_K _
  refine ⟨Models142.spatialK _ (cover 0), Patterns139.closed _,
    (cover 0 (0,2)).exists, ?_⟩
  intro z
  exact (Flank142.tube _ (cover z)).mp ⟨(0,0), support neg z⟩

/-- The signed phase difference in the five-tick circuit equals this one square's count. -/
theorem contrast (neg : Bool) : Ribbon142.contrast (links neg) = sign neg := by
  rw [RibbonSurface142.surface, Rect616.horizontalSum]
  simp [Rect616.xy, RibbonSurface142.transverse, links, Patterns139.prescribed,
    pattern, Geometry142.pattern]

end Seeker.Square143
