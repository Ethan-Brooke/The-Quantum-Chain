/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_interference_statements_for_link_geometry_and_receiver_execution
title: Interference in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Interference142.lean and its original source and build records.
statement: Establishes interference results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheInterferenceForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Interference142

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

open APFOne.AWaysCarrying APFOne.Quarter

open Seeker.Patterns139

private theorem rz : relay zN = zN := rfl

private theorem tz : trueFrom zN zN = zN := rfl

private theorem phz (j : ZMod 4) : iPow j zN = zN := iPow_zero_num _

theorem paths (A : ℤ → ℤ → ZMod 4) (u v : ℤ) :
    five A u v = mix (A 0 2) (A 0 1) u v := by
  unfold five mix
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [runW,tickThrough,pickup,detector,behind,ahead,onlyAt,V3.mk.injEq,
    links,primitive,rz,tz,phz,iPow_zero,h21]

private theorem zeroIff (a b : ZMod 4) (u v : ℤ) :
    mix a b u v = zN ↔ a + b = 0 ∨ (u = 0 ∧ v = 0) := by
  generalize h : -a = c
  have hab : a+b=0 ↔ b=c := by rw [← h]; constructor <;> intro e <;> abel_nf at * <;> grind
  rw [hab]
  unfold mix
  rw [h]
  have four (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
  have v0 : (0 : ZMod 4).val = 0 := rfl
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  rcases four b with rfl|rfl|rfl|rfl <;> rcases four c with rfl|rfl|rfl|rfl <;>
    simp +decide [iPow,v0,v1,v2,v3,Function.iterate_succ_apply',iTurn,turnInPlace,qmul,
      trueFrom,relay,zN,Num4.mk.injEq] <;> omega

theorem visible (A : ℤ → ℤ → ZMod 4) (u v : ℤ) :
    five A u v ≠ zN ↔ A 0 2 + A 0 1 ≠ 0 ∧ (u ≠ 0 ∨ v ≠ 0) := by
  rw [paths, ne_eq, zeroIff]
  tauto

theorem upper (A : ℤ → ℤ → ZMod 4) (u v : ℤ) :
    (five A u v).y = 0 ∧ (five A u v).z = 0 := by rw [paths]; exact ⟨rfl,rfl⟩

theorem responds (A : ℤ → ℤ → ZMod 4) (u v : ℤ) (live : u ≠ 0 ∨ v ≠ 0) :
    five A u v ≠ zN ↔ A 0 2 + A 0 1 ≠ 0 := by
  rw [paths, ne_eq, zeroIff]
  tauto

theorem edge (A : ℤ → ℤ → ZMod 4) (u v : ℤ) (live : u ≠ 0 ∨ v ≠ 0)
    (hk : APFOne.TilingUnderH.K (Rect616.planeTurns (links A) 0)) :
    five A u v ≠ zN ↔ APFOccupant.LocalHalfTurn.SameLoop
      (Rect616.planeTurns (links A) 0) (0,2) (1,2) := by
  have read := Rect616.horizontalIff _ 0 2 0 hk
  rw [Rect616.horizontalSum] at read
  exact (responds A u v live).trans (by simpa [Rect616.xy, prescribed] using read)

end Seeker.Interference142
