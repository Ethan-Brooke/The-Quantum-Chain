/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_shift_statements_for_link_geometry_and_receiver_execution
title: Shift in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Shift142.lean and its original source and build records.
statement: Two admissible closed K link patterns agree on the entire received joint at the twenty-step probe even though their queried upper edges disagree.
-/
import Definitions.Def_APFSeeker_TheShiftForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Shift142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFPaper6.TurnRule3 APFOccupant.LocalHalfTurn APFPaper6.TwoWaysGrid

open Seeker.LocalLoop141 Seeker.Incidence139

theorem cover : K tiling := by
  rintro ⟨x,y⟩
  let j := y-y%2
  let i := x-(x-offset j)%2
  refine ⟨(i,j), ?_, ?_⟩
  · change (j%2=0 ∧ (i-offset j)%2=0) ∧ (x-i=0 ∨ x-i=1) ∧ (y-j=0 ∨ y-j=1)
    dsimp only [i,j]; omega
  · rintro ⟨a,b⟩ ⟨⟨hb,ha⟩, hx,hy⟩
    change b%2=0 at hb
    change y-b=0 ∨ y-b=1 at hy
    have eq : b = j := by dsimp [j]; omega
    subst b
    change (a-offset j)%2=0 at ha
    change x-a=0 ∨ x-a=1 at hx
    have ex : a = i := by dsimp only [i]; omega
    rw [ex]

theorem realized : closure (squareFlux links) ∧ turned links = tiling := by
  refine ⟨Patterns139.closed _, ?_⟩
  ext ⟨x,y⟩
  change squareFlux (Patterns139.links pattern) 2 (x,y,0) ≠ 0 ↔ row x y
  rw [Patterns139.prescribed]
  by_cases h : row x y
  · simpa [pattern,h] using (show (1 : ZMod 4) ≠ 0 by decide)
  · simp [pattern,h]

theorem noTop : ¬SameLoop tiling (1,2) (0,2) := by
  rintro ⟨⟨x,y⟩,h,h1,h0⟩
  change y%2=0 ∧ (x-offset y)%2=0 at h
  simp only [corner] at h1 h0
  have yy : y=2 := by omega
  subst y
  simp [offset] at h
  omega

private theorem lowerLinks (i : Fin 3) (p : V3) (hy : p.y ≤ 1) :
    links i p = Geometry142.link false i p := by
  have rowEq : (fun x => pattern x p.y) = fun x => Geometry142.pattern false x p.y := by
    funext x
    have ne : p.y ≠ 2 := by omega
    simp [pattern, row, offset, ne, Geometry142.pattern]
  simp [links, Geometry142.link, Patterns139.links, rowEq]

/-- Two admissible closed K link patterns agree on the entire received joint at
    the twenty-step probe even though their queried upper edges disagree. -/
theorem witness :
    closure (squareFlux links) ∧ K (turned links) ∧
    ¬ SameLoop (turned links) (1,2) (0,2) ∧
    SameLoop (turned (Geometry142.link false)) (1,2) (0,2) ∧
    Native142.value links 20 ⟨0,-5,-5⟩ = Native142.value (Geometry142.link false) 20 ⟨0,-5,-5⟩ := by
  refine ⟨realized.1, realized.2.symm ▸ cover, realized.2.symm ▸ noTop,
    (Geometry142.top false).2.mpr rfl, Native142.shallowTwenty _ _ lowerLinks⟩

end Seeker.Shift142
