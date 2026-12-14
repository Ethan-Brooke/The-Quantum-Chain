/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_late_statements_for_signed_receiver_tests
title: Late in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Late161.lean and its original source and build records.
statement: With the first sign supplied, the positive port can be compared to it.
-/
import Definitions.Def_APFSeeker_TheLateForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Late161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid Seeker.Impulse161 Seeker.Response161

theorem values (first middle target : Bool) :
    let L := link first middle target
    Rect616.vertical L 2 0 0 = Patch161.sign first ∧
    Rect616.vertical L 2 (-4) 0 = Patch161.sign middle ∧
    Rect616.vertical L 4 (-4) 0 = Patch161.sign target := by
  cases first <;> cases middle <;> cases target <;> decide +kernel

private theorem port00 (target offer : Bool) :
    ((lower false false target offer).1 ≠ 0 ∨ (lower false false target offer).2 ≠ 0) ↔
      offer = target := by
  cases target <;> cases offer <;> decide +kernel

private theorem port01 (target offer : Bool) :
    ((lower false true target offer).1 ≠ 0 ∨ (lower false true target offer).2 ≠ 0) ↔
      offer = target := by
  cases target <;> cases offer <;> decide +kernel

private theorem port10 (target offer : Bool) :
    ((lower true false target offer).1 ≠ 0 ∨ (lower true false target offer).2 ≠ 0) ↔
      offer = target := by
  cases target <;> cases offer <;> decide +kernel

private theorem port11 (target offer : Bool) :
    ((lower true true target offer).1 ≠ 0 ∨ (lower true true target offer).2 ≠ 0) ↔
      offer = target := by
  cases target <;> cases offer <;> decide +kernel

private theorem port (first middle target offer : Bool) :
    ((lower first middle target offer).1 ≠ 0 ∨ (lower first middle target offer).2 ≠ 0) ↔
      offer = target := by
  cases first <;> cases middle
  · exact port00 target offer
  · exact port01 target offer
  · exact port10 target offer
  · exact port11 target offer

/-- At this later clock the two complementary lower ports encode the target
turn on all eight sources, independently of both other assigned turns. -/
theorem guard (first middle target offer : Bool) (f : JField) :
    openFirstAt (dst offer) false
      (runField (link first middle target) axes (madeFirstF (Word160.detector .across) false f)) ↔
    openFirstAt (Word160.detector .across) false f ∧ offer = target := by
  rw [openIff]
  exact and_congr_right (fun _ => port first middle target offer)

/-- With the first sign supplied, the positive port can be compared to it. -/
theorem equalityIff (first middle target : Bool) :
    Rect616.vertical (link first middle target) 2 0 0 =
      Rect616.vertical (link first middle target) 4 (-4) 0 ↔ first = target := by
  obtain ⟨a,_,b⟩ := values first middle target
  rw [a,b]
  cases first <;> cases target <;> decide

end Seeker.Late161
