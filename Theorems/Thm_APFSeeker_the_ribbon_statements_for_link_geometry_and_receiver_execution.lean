/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_ribbon_statements_for_link_geometry_and_receiver_execution
title: Ribbon in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Ribbon142.lean and its original source and build records.
statement: The same addressed joint-field test on a general three-dimensional link table.
-/
import Definitions.Def_APFSeeker_TheRibbonForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Ribbon142

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

open APFOne.AWaysCarrying APFOne.Quarter Seeker.Interference142

private theorem left (a : ZMod 4) (q : Num4) :
    trueFrom (iPow a q) zN = iPow a (trueFrom q zN) := by
  rw [iPow_trueFrom,iPow_zero_num]

private theorem right (a : ZMod 4) (q : Num4) :
    trueFrom zN (iPow a q) = iPow a (trueFrom zN q) := by
  rw [iPow_trueFrom,iPow_zero_num]

theorem sumPaths (L : LinksQ) (u v : ℤ) :
    carry L u v = iPow (L 2 ⟨1,2,3⟩) (five (surrogate L) u v) := by
  have hz : relay zN = zN := rfl
  have tz : trueFrom zN zN = zN := rfl
  have pz (a : ZMod 4) : iPow a zN = zN := iPow_zero_num _
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [carry,five,runW,tickThrough,detector,pickup,onlyAt,behind,ahead,V3.mk.injEq,
    Patterns139.links,Patterns139.primitive,hz,tz,pz,h21,iPow_zero,
    left,right,relay_iPow,← iPow_add,surrogate,northArm,southArm]
  congr 1
  congr 1
  congr 1
  abel_nf

private theorem powNZ (a : ZMod 4) (q : Num4) : iPow a q ≠ zN ↔ q ≠ zN := by
  constructor
  · intro h e
    subst q
    exact h (iPow_zero_num a)
  · intro h e
    have undo := congrArg (iPow (-a)) e
    rw [← iPow_add,neg_add_cancel,iPow_zero,iPow_zero_num] at undo
    exact h undo

theorem responds (L : LinksQ) (u v : ℤ) :
    carry L u v ≠ zN ↔ contrast L ≠ 0 ∧ (u ≠ 0 ∨ v ≠ 0) := by
  rw [sumPaths,powNZ,visible]
  simp [surrogate,contrast,sub_eq_add_neg,add_comm]

/-- The same addressed joint-field test on a general three-dimensional link table. -/
theorem reads (L : LinksQ) (f : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openFirstAt detector true (Receiver142.clockLeg L f) ↔
    APFPaper6.TwoWaysGrid.openFirstAt pickup false f ∧ contrast L ≠ 0 := by
  let field := Receiver142.clockLeg L f
  have each (q : V3) : APFPaper6.TwoWays.firstOpen true (field detector q) ↔
      APFPaper6.TwoWays.firstOpen false (f pickup q) ∧ contrast L ≠ 0 := by
    have col (b : Bool) : Receiver142.column b q field detector =
        carry L (Receiver142.component b (f pickup q)).1 (Receiver142.component b (f pickup q)).2 := by
      unfold field Receiver142.clockLeg carry
      simp only [Receiver142.nextCol,Receiver142.selected,runW]
    have up (b : Bool) : (Receiver142.column b q field detector).y = 0 ∧
        (Receiver142.column b q field detector).z = 0 := by
      rw [col b,sumPaths]
      let n := five (surrogate L) (Receiver142.component b (f pickup q)).1
        (Receiver142.component b (f pickup q)).2
      have hu : n.y = 0 ∧ n.z = 0 := upper _ _ _
      have restored : n = trueFrom n zN := by
        cases hn : n with
        | mk r x y z => rw [hn] at hu; simp_all [trueFrom]
      change (iPow _ n).y = 0 ∧ (iPow _ n).z = 0
      have phase := congrArg (iPow (L 2 ⟨1,2,3⟩)) restored
      rw [iPow_trueFrom,iPow_zero_num] at phase
      exact ⟨congrArg Num4.y phase,congrArg Num4.z phase⟩
    rw [Receiver142.rows _ (up true) (up false),Receiver142.liveAt]
    change Receiver142.column true q field detector ≠ zN ∨ Receiver142.column false q field detector ≠ zN ↔ _
    rw [col true,col false,responds,responds]
    tauto
  change (∃ q, APFPaper6.TwoWays.firstOpen true (field detector q)) ↔ _
  simp only [each,APFPaper6.TwoWaysGrid.openFirstAt]
  constructor
  · rintro ⟨q,h,g⟩
    exact ⟨⟨q,h⟩,g⟩
  · rintro ⟨⟨q,h⟩,g⟩
    exact ⟨q,h,g⟩

end Seeker.Ribbon142
