/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_pickup_statements_for_serial_rectangle_readings
title: Pickup in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Pickup160.lean and its original source and build records.
statement: A real next-tick pickup is available exactly on the old lower port's live input.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.Pickup160

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

open APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Links

/-- At the next lower port the already selected column has been relayed once.
All four allowed link phases act invertibly on the lower pair. -/
private theorem lowerSide (n : ZMod 4) (j : Joint2) (a b : Num4) :
    firstOpen false (swapJ
      (trueFrom a (iPow n (relay (swapJ (gainFirst false j)).1)),
       trueFrom b (iPow n (relay (swapJ (gainFirst false j)).2)))) ↔ firstOpen false j := by
  rcases j with ⟨⟨r,x,y,z⟩,⟨R,X,Y,Z⟩⟩
  have four : ∀ k : ZMod 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  rcases four n with rfl | rfl | rfl | rfl <;>
    simp +decide [firstOpen,swapJ,gainFirst,iPow,Function.iterate_succ_apply',iTurn,turnInPlace,qmul,
      relay,trueFrom,Num4.mk.injEq,v1,v2,v3] <;> omega

/-- A real next-tick pickup is available exactly on the old lower port's live input. -/
theorem transfer (L : LinksQ) (f : JField) :
    openFirstAt ⟨2,-1,-3⟩ false
      (tickFirstThrough 2 (L 2) (madeFirstF Receiver148.detector false f)) ↔
    openFirstAt Receiver148.detector false f := by
  apply exists_congr
  intro q
  change firstOpen false (swapJ
    (trueFrom _ (iPow _ (relay (swapJ (madeFirstF Receiver148.detector false f Receiver148.detector q)).1)),
     trueFrom _ (iPow _ (relay (swapJ (madeFirstF Receiver148.detector false f Receiver148.detector q)).2)))) ↔ _
  simp only [madeFirstF,if_true]
  apply lowerSide

theorem nextOpen (x : StQ (Trial142.context 13)) (h : runsQO Receiver148.make x) :
    openFirstAt ⟨2,-1,-3⟩ false (actQO (Trial142.tick 13) (actQO Receiver148.make x)).1.1.2 :=
  (transfer x.1.2.1 x.1.1.2).2 h

end Seeker.Pickup160
