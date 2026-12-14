/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_read_rect_statements_for_original_field_and_joint_readings
title: Read rect in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, ReadRect141.lean and its original source and build records.
statement: Establishes read rect results for original field and joint readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheReadRectForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.ReadRect141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.Quarter

open APFOccupant.LocalHalfTurn APFOne.TilingUnderH Seeker.Rect616 Seeker.RectRun141

theorem horizontalTurn (L : LinksQ) (x y z : ℤ) :
    yRect L ⟨x,y-1,z⟩ true = iPow (horizontal L x y z) (yRect L ⟨x,y-1,z⟩ false) := by
  simp only [yRect,if_true,Bool.false_eq_true,if_false,xyy,yyx,phase,← iPow_add]
  congr 1
  simp [horizontal,off,sub_eq_add_neg,add_assoc]
  abel

theorem verticalTurn (L : LinksQ) (x y z : ℤ) :
    xRect L ⟨x-1,y,z⟩ true = iPow (vertical L x y z) (xRect L ⟨x-1,y,z⟩ false) := by
  simp only [xRect,if_true,Bool.false_eq_true,if_false,xxy,yxx,phase,← iPow_add]
  congr 1
  simp [vertical,off,sub_eq_add_neg,add_assoc]
  abel

private theorem sameParts (u v : Num4) : u = v ↔
    u.r = v.r ∧ u.x = v.x ∧ u.y = v.y ∧ u.z = v.z := by
  cases u; cases v; simp only [Num4.mk.injEq]

private theorem four (n : ZMod 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  fin_cases n <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem unitMoves (a b : ZMod 4) : iPow a (phase b) ≠ phase b ↔ a ≠ 0 := by
  simp only [ne_eq,sameParts]
  rcases four a with rfl|rfl|rfl|rfl <;>
    rcases four b with rfl|rfl|rfl|rfl <;> decide

theorem horizontalAnswer (L : LinksQ) (x y z : ℤ) (hk : K (planeTurns L z)) :
    yRect L ⟨x,y-1,z⟩ true ≠ yRect L ⟨x,y-1,z⟩ false ↔
    SameLoop (planeTurns L z) (x,y) (x+1,y) := by
  rw [horizontalTurn,← horizontalIff _ _ _ _ hk]
  simp only [yRect,Bool.false_eq_true,if_false,yyx,unitMoves]

theorem verticalAnswer (L : LinksQ) (x y z : ℤ) (hk : K (planeTurns L z)) :
    xRect L ⟨x-1,y,z⟩ true ≠ xRect L ⟨x-1,y,z⟩ false ↔
    SameLoop (planeTurns L z) (x,y) (x,y+1) := by
  rw [verticalTurn,← verticalIff _ _ _ _ hk]
  simp only [xRect,Bool.false_eq_true,if_false,yxx,unitMoves]

end Seeker.ReadRect141
