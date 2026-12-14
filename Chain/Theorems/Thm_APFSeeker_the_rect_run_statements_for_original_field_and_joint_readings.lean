/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_rect_run_statements_for_original_field_and_joint_readings
title: Rect run in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, RectRun141.lean and its original source and build records.
statement: The extreme positive corner after x,y,y sees only the three forward arrivals, even though the interpreter evolves both headings on the full field at each tick.
-/
import Definitions.Def_APFSeeker_TheRectRunForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.RectRun141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

open APFOne.AWaysCarrying APFOne.Quarter

private theorem zeroLiteral : (⟨0,0,0,0⟩ : Num4) = zeroN := rfl

private theorem zeroStep (a b : ZMod 4) :
    trueFrom (iPow a (relay zeroN)) (iPow b (relay zeroN)) = zeroN := by
  have hz : relay zeroN = zeroN := rfl
  rw [hz,zeroN,iPow_zero_num,iPow_zero_num]
  rfl

private theorem frontStep (a b c : ZMod 4) :
    trueFrom (iPow a (relay (phase c))) (iPow b (relay zeroN)) = phase (a+c) := by
  have hz : relay zeroN = zeroN := rfl
  rw [hz,zeroN,iPow_zero_num]
  fin_cases a <;> fin_cases c <;> decide

private theorem oneStep (a b : ZMod 4) :
    trueFrom (iPow a (relay unitN)) (iPow b (relay zeroN)) = phase a := by
  have eq : phase 0 = unitN := rfl
  simpa only [eq,add_zero] using frontStep a b 0

/-- The extreme positive corner after x,y,y sees only the three forward arrivals,
even though the interpreter evolves both headings on the full field at each tick. -/
theorem xyy (L : LinksQ) (p : V3) :
    runW L [.tick 0,.tick 1,.tick 1] (onlyAt p unitN) (off p 1 2) =
      phase (L 1 (off p 1 1) + (L 1 (off p 1 0) + L 0 p)) := by
  cases p
  norm_num [runW,tickThrough,off,behind,ahead,onlyAt,V3.mk.injEq,sub_eq_add_neg,
    add_assoc,zeroLiteral,zeroStep,oneStep,frontStep]

theorem yyx (L : LinksQ) (p : V3) :
    runW L [.tick 1,.tick 1,.tick 0] (onlyAt p unitN) (off p 1 2) =
      phase (L 0 (off p 0 2) + (L 1 (off p 0 1) + L 1 p)) := by
  cases p
  norm_num [runW,tickThrough,off,behind,ahead,onlyAt,V3.mk.injEq,sub_eq_add_neg,
    add_assoc,zeroLiteral,zeroStep,oneStep,frontStep]

theorem xxy (L : LinksQ) (p : V3) :
    runW L [.tick 0,.tick 0,.tick 1] (onlyAt p unitN) (off p 2 1) =
      phase (L 1 (off p 2 0) + (L 0 (off p 1 0) + L 0 p)) := by
  cases p
  norm_num [runW,tickThrough,off,behind,ahead,onlyAt,V3.mk.injEq,sub_eq_add_neg,
    add_assoc,zeroLiteral,zeroStep,oneStep,frontStep]

theorem yxx (L : LinksQ) (p : V3) :
    runW L [.tick 1,.tick 0,.tick 0] (onlyAt p unitN) (off p 2 1) =
      phase (L 0 (off p 1 1) + (L 0 (off p 0 1) + L 1 p)) := by
  cases p
  norm_num [runW,tickThrough,off,behind,ahead,onlyAt,V3.mk.injEq,sub_eq_add_neg,
    add_assoc,zeroLiteral,zeroStep,oneStep,frontStep]

end Seeker.RectRun141
