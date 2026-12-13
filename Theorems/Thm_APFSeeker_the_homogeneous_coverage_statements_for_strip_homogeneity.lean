/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_homogeneous_coverage_statements_for_strip_homogeneity
title: Homogeneous coverage in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, HomogeneousCoverage159.lean and its original source and build records.
statement: The distant-hole field passes the native guard; the spatial H3 source condition would exclude that field already at the launch.
-/
import Theorems.Thm_APFSeeker_the_hole_statements_for_strip_homogeneity
import Theorems.Thm_APFOne_in_space_K_closure_every_place_alike_and_one_odd_loop_square_give_the_quarter_turn_about_every_tube_so_one_tube_direction_and_the_tube_array_in_every_section

set_option autoImplicit false

namespace Seeker.HomogeneousCoverage159

open APFOne APFOne.Quarter APFOne.TubesInSpace Seeker.Incidence139

open APFPaper1.Continuation Seeker.Receiver148 Seeker.Rect616 Seeker.Patterns139

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

/-- A single physical flux witness propagates through the geometric H3 orbit.
The preserved quantity is nonvanishing of signed flux. Unique incidence is unnecessary. -/
theorem coverage (f : Fin 3 → Place → ZMod 4) (H : H3 f)
    (n : Fin 3) (s : Place) (turned : f n s ≠ 0) (v : Place) :
    ∃ m t, f m t ≠ 0 ∧ corner3 v m t := by
  obtain ⟨r,delta,kept,reaches⟩ := H s v
  exact ⟨axisImg r n,imgLower r delta n s,
    a_kept_flux_takes_a_loop_square_to_a_loop_square f r delta kept n s turned,
    reaches ▸ corner_image r delta s n s (corner_self n s)⟩

/-- A nonzero named detector sum supplies a nonzero incident face, even when
the individual fluxes are arbitrary elements of ZMod 4. -/
theorem detectorSeed (A : ℤ → ℤ → ZMod 4) (hit : vertical (links A) 2 0 0 ≠ 0) :
    ∃ n s, squareFlux (links A) n s ≠ 0 := by
  rw [verticalSum] at hit
  by_cases h : xy (links A) 2 0 0 ≠ 0
  · exact ⟨2,(2,0,0),h⟩
  · refine ⟨2,(2-1,0,0),?_⟩
    change xy (links A) (2-1) 0 0 ≠ 0
    intro h'
    exact hit (by rw [not_ne_iff.mp h,h',add_zero])

/-- Apply H3 to exactly the initial flux of a completed original 148 detector
word. Actual admission supplies the successful guard. No further cost is inferred. -/
theorem ofNamedAdmission (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (k : Fin 2) (A : ℤ → ℤ → ZMod 4)
    (H : H3 (squareFlux (links A)))
    (admitted : InClassQO C gTwo (liftRoom (links A) (start site b Pair083.named83))
      ⟨gTwo,full k⟩) (v : Place) :
    ∃ n s, squareFlux (links A) n s ≠ 0 ∧ corner3 v n s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,iffAdm,_⟩ := Trial148.named C hc hr b k A
  obtain ⟨n,s,turned⟩ := detectorSeed A ((iffAdm.mp admitted).1)
  exact coverage _ H n s turned v

/-- The distant-hole field passes the native guard; the spatial H3 source
condition would exclude that field already at the launch. -/
theorem holeFailsH3 (R : ℕ) : ¬ H3 (squareFlux (links (Hole159.pattern R))) := by
  intro H
  have hit : vertical (links (Hole159.pattern R)) 2 0 0 ≠ 0 := by rw [Hole159.detector]; decide
  obtain ⟨n,s,turned⟩ := detectorSeed _ hit
  exact Hole159.hole R 0 (coverage _ H n s turned _)

end Seeker.HomogeneousCoverage159
