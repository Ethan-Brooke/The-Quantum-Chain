/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_held_clock_statements_for_signed_circuit_records
title: Held clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, HeldClock140.lean and its original source and build records.
statement: The native opposite-valued observations still enter with two positive occurrences when both are counted once. Explicit subtraction supplies the distinct opposed drawing.
-/
import Definitions.Def_APFSeeker_TheHeldClockForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.HeldClock140

open APFPaper5.K1.SideAndRing (held)

open APFOccupant.HeldRing (forall_held)

open APFPaper5.K2.RunOfKnocks APFPaper5.K2.Record145 APFOriented

/-- The opposite clock moment is already represented on two other cells of this ring. -/
theorem opposite : ∀ r : Ring, held r → other r = knock (knock (now r)) := by
  rw [forall_held]
  decide

theorem signed : ∀ r : Ring, held r →
    reading (other r) = -reading (now r) ∧ reading (other r) ≠ 0 := by
  rw [forall_held]
  decide

/-- One held ring's fixed cell decoder cannot retain the first number and flip only
    the second, even if intermediate states are allowed to leave the held sector. -/
theorem noSelectiveFlip (r s : Ring) (hr : held r) (hs : held s)
    (keep : reading (now s) = reading (now r)) :
    reading (other s) = reading (other r) ∧ reading (other s) ≠ -reading (other r) := by
  have e : reading (other s) = reading (other r) := by
    rw [(signed s hs).1, keep, (signed r hr).1]
  refine ⟨e,?_⟩
  rw [e]
  revert hr
  change (fun t : Ring => held t → reading (other t) ≠ -reading (other t)) r
  exact ((forall_held (fun t => reading (other t) ≠ -reading (other t))).mpr (by decide)) r

/-- The native opposite-valued observations still enter with two positive occurrences
    when both are counted once. Explicit subtraction supplies the distinct opposed drawing. -/
theorem drawings (r : Ring) (hr : held r) :
    once (now r) + once (other r) = restMoments (now r) ∧
    once (now r) - once (other r) = opposedRest (now r) ∧
    restMoments (now r) ≠ opposedRest (now r) := by
  rw [opposite r hr]
  refine ⟨rfl,rfl,?_⟩
  generalize now r = x
  intro e
  have atSecond := congrFun e (knock (knock x))
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> contradiction

end Seeker.HeldClock140
