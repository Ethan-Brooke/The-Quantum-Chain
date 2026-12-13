/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_rectangle_clock_statements_for_original_field_and_joint_readings
title: Rectangle clock in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, RectangleClock141.lean and its original source and build records.
statement: Inserting any native marks, writes, reads, coupled knocks or second-way ticks leaves the constraint on the first-way axis order intact.
-/
import Definitions.Def_APFSeeker_TheRectangleClockForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.RectangleClock141

open APFOne APFPaper1.Continuation

/-- Inserting any native marks, writes, reads, coupled knocks or second-way
    ticks leaves the constraint on the first-way axis order intact. -/
theorem actualOrder {g h : Ctx} (w : Word Fr g h) :
    follows g.1.1 (firstTicks w) = true := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    cases f with
    | grid _ f =>
      cases f <;> first | exact ih | simpa [firstTicks, firstAxis, gridFirstAxis, follows] using ih
    | marks => exact ih
    | knockBoth => exact ih

theorem noRectangleArm {g h : Ctx} (w : Word Fr g h) :
    ¬ rectangleArm (firstTicks w) := by
  intro arm
  have kept := actualOrder w
  have excluded : ∀ k : Fin 3,
      follows k [0,1,1] = false ∧ follows k [1,1,0] = false ∧
      follows k [0,0,1] = false ∧ follows k [1,0,0] = false := by decide
  obtain ⟨a,b,c,d⟩ := excluded g.1.1
  rcases arm with e | e | e | e <;> rw [e] at kept <;> simp_all

end Seeker.RectangleClock141
