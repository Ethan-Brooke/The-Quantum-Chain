/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_the_schedule_statements_for_native_relay_on_a_fixed_flight
title: Schedule in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Schedule157.lean and its original source and build records.
statement: Two independently executed words with the same ordered field actions give the same field from equal initial fields. The starting books, marks, and word endpoints may differ.
-/
import Definitions.Def_APFSeeker_TheScheduleForNativeRelayOnAFixedFlight

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid (JField madeF madePairF tickFirst tickSecond)

namespace Seeker.Schedule157

private theorem fragmentField {g h : Ctx} (f : Fr g h) (x : St g) :
    (act f x).1.2 = (fragmentActions f).foldl applyAction x.1.2 := by
  cases f with
  | marks => rfl
  | knockBoth => rfl
  | grid b f => cases f <;> rfl

/-- Field projection of an actual execution. Source and grid tests may still prevent execution,
and omitted reads may still keep paid addresses. -/
theorem fieldOfExecution {g h : Ctx} (w : Word Fr g h) {x : St g} {z : St h}
    (run : Executes step w x z) :
    z.1.2 = (actions w).foldl applyAction x.1.2 := by
  induction w with
  | nil => subst z; rfl
  | cons f rest ih =>
    obtain ⟨_, ⟨_, rfl⟩, tail⟩ := run
    rw [actions, List.foldl_append, ← fragmentField]
    exact ih tail

/-- Two independently executed words with the same ordered field actions give the same
field from equal initial fields. The starting books, marks, and word endpoints may differ. -/
theorem sameField {g h g' h' : Ctx} (u : Word Fr g h) (v : Word Fr g' h')
    {x : St g} {y : St g'} {z : St h} {q : St h'}
    (start : x.1.2 = y.1.2) (schedule : actions u = actions v)
    (left : Executes step u x z) (right : Executes step v y q) :
    z.1.2 = q.1.2 := by
  rw [fieldOfExecution u left, fieldOfExecution v right, schedule, start]

end Seeker.Schedule157
