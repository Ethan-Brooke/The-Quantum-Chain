/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_unit_statements_for_signed_circuit_records
title: Unit in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, Unit140.lean and its original source and build records.
statement: Both link fields meet the original four-table visibility requirement globally. Only the sparse field has the exactly-one incidence of K3.
-/
import Definitions.Def_APFSeeker_TheUnitForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.Unit140

open APFOne APFOne.TubesInSpace APFOne.TheHandOfAPlace

open APFOne.SibsFluxClosure (LinksQ)

open APFPaper6.TurnRule3 (V3)

open APFPaper6.MarkGrid (behind)

open Seeker.Incidence139 Seeker.Patterns139

private theorem fluxStripe (p : V3) : loopXY stripe p = if p.x % 2 = 0 then 1 else 0 := by
  change squareFlux stripe 2 (p.x,p.y,p.z) = _
  rw [stripe,prescribed]; simp

theorem visibleStripe (p : V3) : seesTheUnit stripe p := by
  apply (a_place_sees_its_unit_through_its_four_loop_tables_just_where_the_flux_on_some_side_of_it_is_odd _ _).2
  right; right; right; left
  simp only [northFlux,fluxStripe]
  change (if p.x % 2 = 0 then (1 : ZMod 4) else 0) +
    (if (p.x - 1) % 2 = 0 then 1 else 0) = 1
  by_cases h : p.x % 2 = 0
  · simp [h,show (p.x-1)%2 ≠ 0 by omega]
  · simp [h,show (p.x-1)%2 = 0 by omega]

theorem stripeFails : ¬ K3 (squareFlux stripe) := by
  intro hk
  have e := meetingForcesSame hk (0,0,0) (2,0,0,0) (2,0,-1,0)
  have a : squareFlux stripe 2 (0,0,0) ≠ 0 := by rw [stripe,prescribed]; decide
  have b : squareFlux stripe 2 (0,-1,0) ≠ 0 := by rw [stripe,prescribed]; decide
  exact (by decide : ((2 : Fin 3),((0,0,0) : Place)) ≠ (2,0,-1,0))
    (e ⟨a,by unfold corner3; decide⟩ ⟨b,by unfold corner3; decide⟩)

private theorem fluxSparse (p : V3) :
    loopXY sparse p = if p.x % 2 = 0 ∧ p.y % 2 = 0 then 1 else 0 := by
  change squareFlux sparse 2 (p.x,p.y,p.z) = _
  rw [sparseFlux]; simp

theorem visibleSparse (p : V3) : seesTheUnit sparse p := by
  apply (a_place_sees_its_unit_through_its_four_loop_tables_just_where_the_flux_on_some_side_of_it_is_odd _ _).2
  by_cases hy : p.y % 2 = 0
  · right; right; right; left
    simp only [northFlux,fluxSparse]
    change (if p.x % 2 = 0 ∧ p.y % 2 = 0 then (1 : ZMod 4) else 0) +
      (if (p.x-1) % 2 = 0 ∧ p.y % 2 = 0 then 1 else 0) = 1
    by_cases hx : p.x % 2 = 0
    · simp [hy,hx,show (p.x-1)%2 ≠ 0 by omega]
    · simp [hy,hx,show (p.x-1)%2 = 0 by omega]
  · right; right; left; left
    simp only [southFlux,fluxSparse]
    change (if p.x % 2 = 0 ∧ (p.y-1) % 2 = 0 then (1 : ZMod 4) else 0) +
      (if (p.x-1) % 2 = 0 ∧ (p.y-1) % 2 = 0 then 1 else 0) = 1
    have hy' : (p.y-1) % 2 = 0 := by omega
    by_cases hx : p.x % 2 = 0
    · simp [hy',hx,show (p.x-1)%2 ≠ 0 by omega]
    · simp [hy',hx,show (p.x-1)%2 = 0 by omega]

/-- Both link fields meet the original four-table visibility requirement globally.
Only the sparse field has the exactly-one incidence of K3. -/
theorem geometry :
    ((∀ p, seesTheUnit sparse p) ∧ closure (squareFlux sparse) ∧ K3 (squareFlux sparse)) ∧
    ((∀ p, seesTheUnit stripe p) ∧ closure (squareFlux stripe) ∧ ¬ K3 (squareFlux stripe)) :=
  ⟨⟨visibleSparse,sparseClosed,sparseMeetsK3⟩,⟨visibleStripe,closed _,stripeFails⟩⟩

end Seeker.Unit140
