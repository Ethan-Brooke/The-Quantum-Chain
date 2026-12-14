/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_receiver_statements_for_link_geometry_and_receiver_execution
title: Receiver in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Receiver142.lean and its original source and build records.
statement: Exactly when the original final make guard opens, for every incoming joint field.
-/
import Definitions.Def_APFSeeker_TheReceiverForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Receiver142

open APFOne.Quarter APFOne.AWaysCarrying

open APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.MarkGrid APFSib.Links Seeker.Interference142

theorem nextCol (first : Bool) (q : V3) (f : JField) (k : Fin 3)
    (L : LinksQ) : column first q (tickFirstThrough k (L k) f) =
      tickThrough k (L k) (column first q f) := by
  funext p
  cases first <;> simp [column,tickFirstThrough,swapJ_swapJ] <;> rfl

theorem selected (first : Bool) (q : V3) (f : JField) :
    column first q (madeFirstF pickup false f) =
    onlyAt pickup ⟨0,0,(component first (f pickup q)).1,(component first (f pickup q)).2⟩ := by
  funext p
  cases first <;> by_cases h : p = pickup <;>
    simp [column, madeFirstF, gainFirst, onlyAt, h, zeroJ, swapJ, component]

theorem columns (A : ℤ → ℤ → ZMod 4) (first : Bool) (q : V3) (f : JField) :
    column first q (clockLeg (Patterns139.links A) f) detector =
      five A (component first (f pickup q)).1 (component first (f pickup q)).2 := by
  unfold clockLeg five
  simp only [nextCol,selected,runW]

theorem rows (j : Joint2)
    (h : (swapJ j).1.y = 0 ∧ (swapJ j).1.z = 0)
    (h' : (swapJ j).2.y = 0 ∧ (swapJ j).2.z = 0) :
    firstOpen true j ↔ (swapJ j).1 ≠ zN ∨ (swapJ j).2 ≠ zN := by
  rcases j with ⟨⟨r,x,y,z⟩,⟨R,X,Y,Z⟩⟩
  simp [swapJ] at h h'
  simp [firstOpen,swapJ,zN,h.1,h.2,h'.1,h'.2,Num4.mk.injEq]
  tauto

theorem liveAt (j : Joint2) : firstOpen false j ↔
    ((component true j).1 ≠ 0 ∨ (component true j).2 ≠ 0) ∨
    ((component false j).1 ≠ 0 ∨ (component false j).2 ≠ 0) := by
  rcases j with ⟨_,⟨a,b,c,d⟩⟩
  simp [component,firstOpen,Num4.mk.injEq]
  tauto

/-- Exactly when the original final make guard opens, for every incoming joint field. -/
theorem reads (A : ℤ → ℤ → ZMod 4) (f : JField) :
    openFirstAt detector true (clockLeg (Patterns139.links A) f) ↔
    openFirstAt pickup false f ∧ A 0 2 + A 0 1 ≠ 0 := by
  have each (q : V3) : firstOpen true (clockLeg (Patterns139.links A) f detector q) ↔
      firstOpen false (f pickup q) ∧ A 0 2 + A 0 1 ≠ 0 := by
    have col (b : Bool) := columns A b q f
    have up (b : Bool) :
        (column b q (clockLeg (Patterns139.links A) f) detector).y = 0 ∧
        (column b q (clockLeg (Patterns139.links A) f) detector).z = 0 := by
      rw [col b]
      exact upper _ _ _
    rw [rows _ (up true) (up false),liveAt]
    change column true q _ detector ≠ zN ∨ column false q _ detector ≠ zN ↔ _
    rw [col true,col false,visible,visible]
    tauto
  simp only [openFirstAt, each]
  constructor
  · rintro ⟨q,h,g⟩
    exact ⟨⟨q,h⟩,g⟩
  · rintro ⟨⟨q,h⟩,g⟩
    exact ⟨q,h,g⟩

end Seeker.Receiver142
