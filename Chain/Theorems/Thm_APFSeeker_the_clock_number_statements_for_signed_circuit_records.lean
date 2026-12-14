/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_clock_number_statements_for_signed_circuit_records
title: Clock number in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockNumber140.lean and its original source and build records.
statement: Two positively read copies at the same orientation now have the exact oppositely drawn clock's oriented multiplicity and Gaussian number. Their raw drawings differ.
-/
import Definitions.Def_APFSeeker_TheClockNumberForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.ClockNumber140

open APFOriented APFPaper5.K2.Record145

open APFPaper5.K1.SideAndRing (held)

open Seeker.HeldClock140 Seeker.ClockWire140

open Seeker.Domain089 (context89)

open Seeker.Dispatch (Room)

theorem equalPairs (k : Fin 2) (s : Room) (h : held (context89 s.2 k)) :
    let r := context89 s.2 k
    let q := context89 (finish k s).2 k
    now q = now r ∧ other q = now r := by
  intro r q
  obtain ⟨hn,ho⟩ := rawSlots k s
  refine ⟨hn,ho.trans ?_⟩
  rw [opposite _ h]
  rcases now r with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem doubleFacts (x : Bool × Bool) :
    once x + once x ≠ opposedRest x ∧
    omult rev (once x + once x) = omult rev (opposedRest x) ∧
    numOf (once x + once x) = numOf (opposedRest x) ∧
    numOf (once x + once x) = reading x + reading x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

/-- Two positively read copies at the same orientation now have the exact oppositely
    drawn clock's oriented multiplicity and Gaussian number. Their raw drawings differ. -/
theorem consumer (k : Fin 2) (s : Room) (h : held (context89 s.2 k)) :
    let r := context89 s.2 k
    let q := context89 (finish k s).2 k
    seen r = restMoments (now r) ∧ seen q ≠ opposedRest (now r) ∧
    omult rev (seen q) = omult rev (opposedRest (now r)) ∧
    numOf (seen q) = numOf (opposedRest (now r)) ∧
    numOf (seen q) = reading (now r) + reading (now r) ∧
    (∀ {β : Type} (read : Drawing (Bool × Bool) → β),
       ReadsOnlyOrientedMultiplicity rev read → read (seen q) = read (opposedRest (now r))) := by
  intro r q
  obtain ⟨hn,ho⟩ := equalPairs k s h
  have init : seen r = restMoments (now r) := (drawings r h).1
  have final : seen q = once (now r) + once (now r) := by unfold seen; rw [hn,ho]
  obtain ⟨diff,eq,number,twice⟩ := doubleFacts (now r)
  rw [final]
  exact ⟨init,diff,eq,number,twice,fun read factors => factors _ _ eq⟩

end Seeker.ClockNumber140
