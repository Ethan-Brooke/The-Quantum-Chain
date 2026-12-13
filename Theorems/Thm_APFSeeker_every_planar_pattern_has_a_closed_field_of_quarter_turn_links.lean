/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_every_planar_pattern_has_a_closed_field_of_quarter_turn_links
title: A signed discrete primitive supplies links for any specified subset of planar squares at every height
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Patterns139; Builder pass 608, section 3.
statement: A signed discrete primitive supplies links for any specified subset of planar squares at every height.
-/
import Definitions.Def_APFSeeker_LinksWithPrescribedPlanarSquareFlux
import Theorems.Thm_APFSeeker_two_closed_link_fields_with_one_turn_sense_disagree_on_unique_square_incidence

set_option autoImplicit false

namespace Seeker.Patterns139

open Seeker.Incidence139
open APFPaper6.TurnRule3 (V3)
open APFPaper6.MarkGrid (ahead)
open APFOne.SibsFluxClosure (LinksQ loopCount)
open APFOne.TubesInSpace (K3 closure up)

theorem increment (f : ℤ → ZMod 4) (x : ℤ) : primitive f (x + 1) - primitive f x = f x := by
  cases x with
  | ofNat n =>
    change (∑ j ∈ Finset.range (n + 1), f (.ofNat j)) - _ = _
    simp [primitive, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero => change 0 - (-(∑ j ∈ Finset.range 1, f (.negSucc j))) = _; simp
    | succ n =>
      change - (∑ j ∈ Finset.range (n + 1), f (.negSucc j)) -
        (-(∑ j ∈ Finset.range (n + 1 + 1), f (.negSucc j))) = _
      rw [Finset.sum_range_succ (n := n+1)]
      abel

theorem prescribed (pattern : ℤ → ℤ → ZMod 4) (n : Fin 3) (p : Place) :
    squareFlux (links pattern) n p = if n = 2 then pattern p.1 p.2.1 else 0 := by
  fin_cases n <;> simp [squareFlux, links, loopCount, ahead, increment]

theorem closed (pattern : ℤ → ℤ → ZMod 4) : closure (squareFlux (links pattern)) := by
  intro p
  simp [prescribed, up]

/-- Every prescribed set of squares in the xy plane has a closed native link field
    turning precisely those squares in one common sense at every height. -/
theorem everyPattern (S : Set (ℤ × ℤ)) : ∃ L : LinksQ, closure (squareFlux L) ∧
    ∀ n p, ((squareFlux L n p = 1) ↔ n = 2 ∧ (p.1, p.2.1) ∈ S) ∧
           ((squareFlux L n p = 0) ↔ ¬ (n = 2 ∧ (p.1, p.2.1) ∈ S)) := by
  classical
  let pattern : ℤ → ℤ → ZMod 4 := fun x y => if (x,y) ∈ S then 1 else 0
  refine ⟨links pattern, closed pattern, ?_⟩
  intro n p
  rw [prescribed]
  by_cases h : n = 2 <;> by_cases hs : (p.1,p.2.1) ∈ S <;> simp [pattern,h,hs] <;> decide

end Seeker.Patterns139
