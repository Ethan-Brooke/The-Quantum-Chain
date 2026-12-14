/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_flat_predecessors_allow_two_turned_squares_at_every_place
title: A pattern of alternating columns meets the flat-predecessor test with two incident squares at each place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Stripe139; Builder pass 608, section 3.
statement: A pattern of alternating columns meets the flat-predecessor test with two incident squares at each place.
-/
import Definitions.Def_APFSeeker_AlternateColumnsOfTurnedSquares
import Theorems.Thm_APFSeeker_every_planar_pattern_has_a_closed_field_of_quarter_turn_links

set_option autoImplicit false

namespace Seeker.Stripe139

open Seeker.Incidence139 Seeker.Patterns139
open APFOne.SibsFluxClosure (LinksQ)
open APFOne.TubesInSpace (corner3 closure K3)

/-- Every active face has a flat x-predecessor. Nevertheless, exactly the two named
    active faces meet at each vertex. No claim is made about pass 604's allowed moves. -/
theorem behindFlatWithTwo :
    ∃ L : LinksQ, closure (squareFlux L) ∧ ¬ K3 (squareFlux L) ∧
      (∀ n (p : Place), squareFlux L n p ≠ 0 →
        squareFlux L n (p.1 - 1, p.2.1, p.2.2) = 0) ∧
      ∀ (p : Place) n (c : Place), (squareFlux L n c ≠ 0 ∧ corner3 p n c) ↔
        n = 2 ∧ c.1 = leftEdge p.1 ∧ c.2.2 = p.2.2 ∧
          (c.2.1 = p.2.1 ∨ c.2.1 = p.2.1 - 1) := by
  obtain ⟨L, hcl, h⟩ := everyPattern stripes
  have nz (n : Fin 3) (c : Place) :
      squareFlux L n c ≠ 0 ↔ n = 2 ∧ c.1 % 2 = 0 := by
    simpa [stripes] using not_congr (h n c).2
  have ix (v u : ℤ) :
      u % 2 = 0 ∧ (v - u = 0 ∨ v - u = 1) ↔ u = leftEdge v := by
    unfold leftEdge; omega
  have iy (v u : ℤ) : (v - u = 0 ∨ v - u = 1) ↔ u = v ∨ u = v - 1 := by omega
  have two (p : Place) (n : Fin 3) (c : Place) :
      squareFlux L n c ≠ 0 ∧ corner3 p n c ↔
      n = 2 ∧ c.1 = leftEdge p.1 ∧ c.2.2 = p.2.2 ∧
        (c.2.1 = p.2.1 ∨ c.2.1 = p.2.1 - 1) := by
    rw [nz]
    by_cases hn : n = 2
    · subst n
      simp only [true_and, corner3, iy p.2.1]
      constructor
      · rintro ⟨even, hz, hx, hy⟩
        exact ⟨(ix _ _).mp ⟨even,hx⟩,hz.symm,hy⟩
      · rintro ⟨hx,hz,hy⟩
        obtain ⟨he,hr⟩ := (ix _ _).mpr hx
        exact ⟨he,hz.symm,hr,hy⟩
    · simp [hn]
  refine ⟨L,hcl,?_,?_,two⟩
  · intro hk
    have a := (two (0,0,0) 2 (0,0,0)).mpr (by decide)
    have b := (two (0,0,0) 2 (0,-1,0)).mpr (by decide)
    have same := meetingForcesSame hk (0,0,0) (2,(0,0,0)) (2,(0,-1,0)) a b
    exact (by decide : ((2 : Fin 3),((0,0,0) : Place)) ≠ (2,(0,-1,0))) same
  · intro n p hp
    have e := ((nz n p).mp hp).2
    apply (h n _).2.mpr
    change ¬ (n = 2 ∧ (p.1 - 1) % 2 = 0)
    omega

end Seeker.Stripe139
