/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_signed_clock_statements_for_signed_circuit_records
title: Signed clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, SignedClock140.lean and its original source and build records.
statement: The same fixed signed observation produces the exact before/after Record145 drawings, and the coefficient transition is the one in the original sign target.
-/
import Definitions.Def_APFSeeker_TheSignedClockForSignedCircuitRecords

set_option autoImplicit false

open APFOne APFOriented APFPaper5.K2.Record145 APFPaper5.K2.RunOfKnocks

open APFPaper5.K1.SideAndRing (held)

open Seeker.HeldClock140

open Seeker.Domain089 (context89)

namespace Seeker.SignedClock140

private theorem restIsReverse (x : Bool × Bool) : knock (knock x) = rev x := by
  rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl

theorem casesAt (x : Bool × Bool) :
    inSlots x (rev x) = restMoments x ∧ inSlots x x = opposedRest x ∧
    omult rev (once (rev x)) (rev x) = 1 ∧ omult rev (once x) (rev x) = -1 := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

/-- The same fixed signed observation produces the exact before/after Record145
    drawings, and the coefficient transition is the one in the original sign target. -/
theorem afterWrite (s : Dispatch.Room) (k : Fin 2) (h : held (context89 s.2 k)) :
    let x := now (context89 s.2 k)
    let z := ClockWire140.finish k s
    drawn s k = restMoments x ∧ drawn z k = opposedRest x ∧
    drawn z k = Anchor139.signSecond x (drawn s k) ∧
    omult rev (once (other (context89 s.2 k))) (rev x) = 1 ∧
    omult rev (once (other (context89 z.2 k))) (rev x) = -1 := by
  intro x z
  have before : other (context89 s.2 k) = rev x :=
    (opposite _ h).trans (restIsReverse x)
  obtain ⟨same,switched⟩ := ClockWire140.rawSlots k s
  have after : other (context89 z.2 k) = x := by
    rw [switched,before]
    rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl
  obtain ⟨pos,neg,one,minus⟩ := casesAt x
  have old : drawn s k = restMoments x := by
    change inSlots x _ = _
    rw [before,pos]
  have new : drawn z k = opposedRest x := by
    change inSlots (now (context89 z.2 k)) _ = _
    rw [same,after]; exact neg
  exact ⟨old,new,by rw [old,new,Anchor139.signedMoment],
    before ▸ one,after ▸ minus⟩

end Seeker.SignedClock140
