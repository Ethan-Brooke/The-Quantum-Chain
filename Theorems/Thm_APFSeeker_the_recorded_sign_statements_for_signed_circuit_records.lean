/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_recorded_sign_statements_for_signed_circuit_records
title: Recorded sign in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, RecordedSign140.lean and its original source and build records.
statement: At the reached room the posted bit identifies the sign of the second occurrence in the original opposite slot. Both branch words have a native write.
-/
import Theorems.Thm_APFSeeker_the_pos_flag_statements_for_signed_circuit_records
import Theorems.Thm_APFSeeker_the_signed_clock_statements_for_signed_circuit_records

set_option autoImplicit false

open APFOriented APFPaper5.K2.Record145

open Seeker.HeldClock140 Seeker.SignedClock140

open Seeker.Domain089 (context89)

namespace Seeker.RecordedSign140

/-- At the reached room the posted bit identifies the sign of the second occurrence
    in the original opposite slot. Both branch words have a native write. -/
theorem recorded (s : Dispatch.Room) (k : Fin 2) (crossed : Bool)
    (hs : APFPaper5.K1.SideAndRing.held (context89 s.2 k)) :
    let x := now (context89 s.2 k)
    let z := PosFlag140.out k (PosFlag140.before crossed k s)
    let bit := LawsOfForm.value (z.2.2 (PosFlag140.destination k))
    bit = crossed ∧ drawn z k = (if bit then opposedRest x else restMoments x) ∧
      omult rev (once (other (context89 z.2 k))) (rev x) = (if bit then -1 else 1) := by
  intro x z bit
  obtain ⟨old,new,_,pos,neg⟩ := afterWrite s k hs
  have hb : bit = crossed := PosFlag140.branchBit crossed k s hs
  obtain ⟨_,_,keepNow,keepOther,_⟩ := PosFlag140.preserves k (PosFlag140.before crossed k s)
  have eqDraw : drawn z k = drawn (PosFlag140.before crossed k s) k :=
    congrArg₂ inSlots keepNow keepOther
  refine ⟨hb,?_,?_⟩
  · rw [eqDraw,hb]
    cases crossed
    · exact old
    · exact new
  · have eo : other (context89 z.2 k) = other (context89 (PosFlag140.before crossed k s).2 k) := keepOther
    rw [eo,hb]
    cases crossed
    · exact pos
    · exact neg

end Seeker.RecordedSign140
