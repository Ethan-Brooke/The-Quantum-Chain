/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_band_pickup_statements_for_serial_rectangle_readings
title: Band pickup in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, BandPickup160.lean and its original source and build records.
statement: Establishes band pickup results for serial rectangle readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheBandPickupForSerialRectangleReadings

set_option autoImplicit false

namespace Seeker.BandPickup160

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

open APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Interference142 (zN)

open Seeker.Receiver142 (column component)

private theorem splitLive {b : Bool} {v : Num4} (hp : pureSide b v) (ho : openSide b v) :
    openSide true (relay v) ∧ openSide false (relay v) := by
  rcases v with ⟨r,x,y,z⟩
  cases b <;> simp [openSide,pureSide,relay] at * <;> omega

private theorem keepLive (n : ZMod 4) (v : Num4) (b : Bool) :
    openSide b (iPow n v) ↔ openSide b v := by
  cases b
  · exact not_congr ((quarter_turn_links_keep_nought n).2 v)
  · exact not_congr ((quarter_turn_links_keep_nought n).1 v)

private theorem edgeStep (k : Fin 3) (L : V3 → ZMod 4) (f : V3 → Num4) (c : V3) (b : Bool)
    (hf : Front b f c) :
    Front (decide (k=0)) (tickThrough k L f) (toward k c) := by
  obtain ⟨bound,pure,active⟩ := hf
  obtain ⟨upper,lower⟩ := splitLive pure active
  have rise : level (toward k c) = level c + 1 := by
    fin_cases k <;> simp [level,toward,ahead,behind] <;> omega
  have both (p : V3) (hp : level (toward k c) < level p) :
      tickThrough k L f p = zN := by
    have back : level c < level (behind k p) := by
      rw [rise] at hp
      fin_cases k <;> simp [level,behind] at * <;> omega
    have fwd : level c < level (ahead k p) := by
      rw [rise] at hp
      fin_cases k <;> simp [level,ahead] at * <;> omega
    have rz : relay zN = zN := rfl
    simp only [tickThrough,bound _ back,bound _ fwd,rz,iPow_zero_num]
    rfl
  refine ⟨both,?_⟩
  by_cases ax : k=0
  · subst k
    have back : behind 0 (toward 0 c) = c := by cases c; simp [toward,behind,ahead]
    have fwd : level c < level (ahead 0 (toward 0 c)) := by simp [level,toward,ahead]
    have hz := bound _ fwd
    have rz : relay zN = zN := rfl
    simp only [tickThrough,back,hz,rz,iPow_zero_num]
    exact ⟨⟨rfl,rfl⟩,(keepLive (L c) _ true).2 upper⟩
  · have fwd : ahead k (toward k c) = c := by
      cases c; fin_cases k <;> simp_all [toward,behind,ahead]
    have back : level c < level (behind k (toward k c)) := by
      fin_cases k <;> simp_all [level,toward,behind,ahead]
    have hz := bound _ back
    have rz : relay zN = zN := rfl
    simp only [tickThrough,fwd,hz,rz,iPow_zero_num,decide_eq_false ax]
    exact ⟨⟨rfl,rfl⟩,(keepLive _ _ false).2 lower⟩

private theorem atSource (u v : ℤ) (h : ¬ (u=0 ∧ v=0)) :
    Front false (APFPaper6.MarkGrid.onlyAt Receiver148.detector ⟨0,0,u,v⟩) Receiver148.detector := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have off : p ≠ Receiver148.detector := by intro equal; simp [equal] at hp
    simp [APFPaper6.MarkGrid.onlyAt,off,zN]
  · simp [pureSide,APFPaper6.MarkGrid.onlyAt]
  · simpa [openSide,APFPaper6.MarkGrid.onlyAt] using h

private theorem selected (b : Bool) (q : V3) (f : JField) :
    column b q (madeFirstF Receiver148.detector false f) =
      APFPaper6.MarkGrid.onlyAt Receiver148.detector
        ⟨0,0,(component b (f Receiver148.detector q)).1,(component b (f Receiver148.detector q)).2⟩ := by
  funext p
  cases b <;> by_cases h : p = Receiver148.detector <;>
    simp [column,madeFirstF,gainFirst,APFPaper6.MarkGrid.onlyAt,h,zeroJ,swapJ,component]

private theorem columnLive (L : LinksQ) (f : JField) (b : Bool) (q : V3)
    (h : ¬ ((component b (f Receiver148.detector q)).1=0 ∧
             (component b (f Receiver148.detector q)).2=0)) :
    openSide false (column b q (tick7 L f) ⟨4,-3,-5⟩) := by
  simp only [tick7,Receiver142.nextCol,selected]
  have a := atSource _ _ h
  have b1 := edgeStep 2 (L 2) _ _ _ a
  have c := edgeStep 0 (L 0) _ _ _ b1
  have d := edgeStep 1 (L 1) _ _ _ c
  have e := edgeStep 2 (L 2) _ _ _ d
  have g := edgeStep 0 (L 0) _ _ _ e
  have j := edgeStep 1 (L 1) _ _ _ g
  exact (edgeStep 2 (L 2) _ _ _ j).2.2

theorem reaches (L : LinksQ) (f : JField) (h : openFirstAt Receiver148.detector false f) :
    openFirstAt ⟨4,-3,-5⟩ false (tick7 L f) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q,?_⟩
  have pick : ∃ b, ¬ ((component b (f Receiver148.detector q)).1=0 ∧
                       (component b (f Receiver148.detector q)).2=0) := by
    rcases hj : f Receiver148.detector q with ⟨⟨r,x,y,z⟩,⟨R,X,Y,Z⟩⟩
    rw [hj] at hq
    simp [firstOpen,Num4.mk.injEq] at hq
    by_cases up : R=0 ∧ X=0
    · exact ⟨false,by simp [component]; tauto⟩
    · exact ⟨true,by simpa [component] using up⟩
  obtain ⟨b,hb⟩ := pick
  have live := columnLive L f b q hb
  rcases eq : tick7 L f ⟨4,-3,-5⟩ q with ⟨⟨r,x,y,z⟩,⟨R,X,Y,Z⟩⟩
  cases b <;> simp [firstOpen,column,openSide,swapJ,eq,Num4.mk.injEq] at * <;> tauto

private theorem tickField (n : Nat) (s : StQ (Trial142.context n)) :
    (actQO (Trial142.tick n) s).1.1.2 =
      tickFirstThrough (Trial142.clock n + 1) (s.1.2.1 (Trial142.clock n + 1)) s.1.1.2 := rfl

private theorem tickLinks (n : Nat) (s : StQ (Trial142.context n)) :
    (actQO (Trial142.tick n) s).1.2.1 = s.1.2.1 := rfl

private theorem madeField (x : StQ (Trial142.context 13)) :
    (actQO Receiver148.make x).1.1.2 = madeFirstF Receiver148.detector false x.1.1.2 := rfl

private theorem madeLinks (x : StQ (Trial142.context 13)) :
    (actQO Receiver148.make x).1.2.1 = x.1.2.1 := rfl

theorem nextBandOpen (x : StQ (Trial142.context 13)) (h : runsQO Receiver148.make x) :
    openFirstAt ⟨4,-3,-5⟩ false (flight (actQO Receiver148.make x)).1.1.2 := by
  have h13 : Trial142.clock 13 + 1 = 2 := by decide
  have h14 : Trial142.clock 14 + 1 = 0 := by decide
  have h15 : Trial142.clock 15 + 1 = 1 := by decide
  have h16 : Trial142.clock 16 + 1 = 2 := by decide
  have h17 : Trial142.clock 17 + 1 = 0 := by decide
  have h18 : Trial142.clock 18 + 1 = 1 := by decide
  have h19 : Trial142.clock 19 + 1 = 2 := by decide
  simp only [flight,tickField,tickLinks,madeField,madeLinks,h13,h14,h15,h16,h17,h18,h19]
  exact reaches x.1.2.1 x.1.1.2 h

end Seeker.BandPickup160
