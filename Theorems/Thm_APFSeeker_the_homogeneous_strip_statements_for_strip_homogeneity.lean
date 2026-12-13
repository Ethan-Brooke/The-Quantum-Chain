/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_homogeneous_strip_statements_for_strip_homogeneity
title: Homogeneous strip in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, HomogeneousStrip159.lean and its original source and build records.
statement: The exact least-price counterexample with all spatial competitor orientations fails the very same ruled link-geometry condition.
-/
import Theorems.Thm_APFSeeker_the_strip_law_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_period_statements_for_strip_homogeneity
import Theorems.Thm_APFOne_in_space_K_closure_every_place_alike_and_one_odd_loop_square_give_the_quarter_turn_about_every_tube_so_one_tube_direction_and_the_tube_array_in_every_section

set_option autoImplicit false

namespace Seeker.HomogeneousStrip159

open APFOne.TubesInSpace Seeker.Incidence139 Seeker.Rect616

open Seeker.Patterns139 Seeker.StripRead147

/-- Spatial homogeneity of the actual signed face counts, in R135(b)'s link geometry,
forces every strip to obey the flank law. All other hypotheses of the master spatial
classification are discharged on these same initial native links. -/
theorem requiredFlanks (d : ℤ → ℤ) (homogeneous : H3 (squareFlux (links (pattern d)))) (z : ℤ) :
    Flank142.alike (planeTurns (links (pattern d)) z) := by
  let f := squareFlux (links (pattern d))
  have odd : f 2 (0,d 0,0) = 1 := by simp [f,prescribed,pattern]
  obtain ⟨_,⟨c, hc⟩,_⟩ := K_closure_every_place_alike_and_one_odd_count_give_the_tube_array_in_every_section
    f (Models142.spatialK _ (covered d 0)) (closed _) homogeneous 0 (d 0) 0 (Or.inl odd)
  exact (Flank142.tube _ (covered d z)).1 ⟨c,hc z⟩

theorem adjacentOffsets (d : ℤ → ℤ) (homogeneous : H3 (squareFlux (links (pattern d)))) :
    ∀ x : ℤ, x % 2 = 0 → d x % 2 = d (x+2) % 2 :=
  (StripLaw148.flankIffAdjacent d 0).1 (requiredFlanks d homogeneous 0)

/-- The same single-shift source used by Result148.positiveAndOptional fails H3. -/
theorem remoteShiftExcluded :
    ¬ H3 (squareFlux (links (pattern StripControl148.remoteShift))) :=
  fun h => StripControl148.positiveMisaligned.2.2.2 (requiredFlanks _ h 0)

/-- The exact least-price counterexample with all spatial competitor orientations
fails the very same ruled link-geometry condition. -/
theorem leastPriceShiftExcluded : ¬ H3 (squareFlux (links (pattern Period159.offset))) :=
  fun h => Period159.geometry.2.1 (requiredFlanks _ h 0)

end Seeker.HomogeneousStrip159
