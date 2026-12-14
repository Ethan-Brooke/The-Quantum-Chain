/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_rect_probe_statements_for_perpendicular_strip_reading
title: Rect probe in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, RectProbe148.lean and its original source and build records.
statement: The real lower-side make at the end of this legal clock leg tests the perpendicular rectangle on every supplied planar pattern whenever the lower pickup is live.
-/
import Definitions.Def_APFSeeker_TheRectProbeForPerpendicularStripReading

set_option autoImplicit false

namespace Seeker.RectProbe148

open APFOne APFOne.Quarter APFOne.AWaysCarrying APFSib.Links

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

open APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open Seeker.Interference142 (zN)

open Seeker.Patterns139 (links primitive)

private theorem pullLeft (a : ZMod 4) (q : Num4) :
    trueFrom (iPow a q) zN = iPow a (trueFrom q zN) := by
  rw [iPow_trueFrom,iPow_zero_num]

private theorem pullRight (a : ZMod 4) (q : Num4) :
    trueFrom zN (iPow a q) = iPow a (trueFrom zN q) := by
  rw [iPow_trueFrom,iPow_zero_num]

private theorem paths (A : ℤ → ℤ → ZMod 4) (u v : ℤ) :
    five A u v = iPow (-(links A) 1 detector)
      (mixed (-(links A) 1 ⟨1,0,-3⟩) (-(links A) 1 ⟨3,0,-3⟩) u v) := by
  have rz : relay zN = zN := rfl
  have tz : trueFrom zN zN = zN := rfl
  have phz (a : ZMod 4) : iPow a zN = zN := iPow_zero_num _
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [five,mixed,plus,minus,runW,tickThrough,pickup,detector,behind,ahead,onlyAt,
    V3.mk.injEq,links,rz,tz,phz,iPow_zero,h21,pullLeft,pullRight,relay_iPow]

private theorem zeroIff (a b : ZMod 4) (u v : ℤ) :
    mixed a b u v = zN ↔ a = b ∨ (u = 0 ∧ v = 0) := by
  have four : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have v0 : (0 : ZMod 4).val = 0 := rfl
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  rcases four a with rfl|rfl|rfl|rfl <;> rcases four b with rfl|rfl|rfl|rfl <;>
    simp +decide [mixed,plus,minus,iPow,v0,v1,v2,v3,Function.iterate_succ_apply',iTurn,
      turnInPlace,qmul,trueFrom,relay,zN,Num4.mk.injEq] <;> omega

private theorem phaseNZ (a : ZMod 4) (q : Num4) : iPow a q ≠ zN ↔ q ≠ zN := by
  constructor
  · rintro ne rfl
    exact ne (iPow_zero_num _)
  · intro ne he
    have undo := congrArg (iPow (-a)) he
    rw [← iPow_add,neg_add_cancel,iPow_zero,iPow_zero_num] at undo
    exact ne undo

private theorem difference (A : ℤ → ℤ → ZMod 4) :
    -(links A) 1 ⟨1,0,-3⟩ = -(links A) 1 ⟨3,0,-3⟩ ↔
      Rect616.vertical (links A) 2 0 0 = 0 := by
  rw [Rect616.verticalSum]
  simp only [Rect616.xy,Patterns139.prescribed, if_true,eq_self]
  change -primitive (fun x => A x 0) 1 = -primitive (fun x => A x 0) 3 ↔ A 2 0 + A 1 0 = 0
  have i1 := Patterns139.increment (fun x => A x 0) 1
  have i2 := Patterns139.increment (fun x => A x 0) 2
  change primitive _ 2 - primitive _ 1 = A 1 0 at i1
  change primitive _ 3 - primitive _ 2 = A 2 0 at i2
  rw [← i1, ← i2]
  constructor <;> intro h <;> abel_nf at * <;> grind

private theorem visible (A : ℤ → ℤ → ZMod 4) (u v : ℤ) :
    five A u v ≠ zN ↔ (u ≠ 0 ∨ v ≠ 0) ∧ Rect616.vertical (links A) 2 0 0 ≠ 0 := by
  rw [paths,phaseNZ,ne_eq,zeroIff,difference]
  tauto

private theorem lowerOnly (A : ℤ → ℤ → ZMod 4) (u v : ℤ) :
    (five A u v).r = 0 ∧ (five A u v).x = 0 := by
  rw [paths]
  unfold mixed minus
  rw [iPow_trueFrom,iPow_zero_num]
  exact ⟨rfl,rfl⟩

private theorem selected (first : Bool) (q : V3) (f : JField) :
    Receiver142.column first q (madeFirstF pickup false f) =
    onlyAt pickup ⟨0,0,(Receiver142.component first (f pickup q)).1,
      (Receiver142.component first (f pickup q)).2⟩ := by
  funext p
  cases first <;> by_cases h : p = pickup <;>
    simp [Receiver142.column,madeFirstF,gainFirst,onlyAt,h,zeroJ,swapJ,Receiver142.component]

private theorem rows (j : Joint2)
    (ha : (swapJ j).1.r = 0 ∧ (swapJ j).1.x = 0)
    (hb : (swapJ j).2.r = 0 ∧ (swapJ j).2.x = 0) :
    firstOpen false j ↔ (swapJ j).1 ≠ zN ∨ (swapJ j).2 ≠ zN := by
  rcases j with ⟨⟨r,x,y,z⟩,⟨R,X,Y,Z⟩⟩
  simp [swapJ] at ha hb
  simp [firstOpen,swapJ,zN,ha.1,ha.2,hb.1,hb.2,Num4.mk.injEq]
  tauto

/-- The real lower-side make at the end of this legal clock leg tests the perpendicular
rectangle on every supplied planar pattern whenever the lower pickup is live. -/
theorem reads (A : ℤ → ℤ → ZMod 4) (f : JField) :
    openFirstAt detector false (leg (links A) f) ↔
      openFirstAt pickup false f ∧ Rect616.vertical (links A) 2 0 0 ≠ 0 := by
  let field := leg (links A) f
  have each (q : V3) : firstOpen false (field detector q) ↔
      firstOpen false (f pickup q) ∧ Rect616.vertical (links A) 2 0 0 ≠ 0 := by
    have col (b : Bool) : Receiver142.column b q field detector =
        five A (Receiver142.component b (f pickup q)).1 (Receiver142.component b (f pickup q)).2 := by
      unfold field leg five
      simp only [Receiver142.nextCol,selected,runW]
    have low (b : Bool) : (Receiver142.column b q field detector).r = 0 ∧
        (Receiver142.column b q field detector).x = 0 := by
      rw [col b]
      exact lowerOnly _ _ _
    rw [rows _ (low true) (low false),Receiver142.liveAt]
    change Receiver142.column true q _ detector ≠ zN ∨ Receiver142.column false q _ detector ≠ zN ↔ _
    rw [col true,col false,visible,visible]
    tauto
  change (∃ q, firstOpen false (field detector q)) ↔ _
  simp only [each,openFirstAt]
  constructor
  · rintro ⟨q,h,v⟩
    exact ⟨⟨q,h⟩,v⟩
  · rintro ⟨⟨q,h⟩,v⟩
    exact ⟨q,h,v⟩

end Seeker.RectProbe148
