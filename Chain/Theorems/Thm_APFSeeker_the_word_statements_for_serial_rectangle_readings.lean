/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_word_statements_for_serial_rectangle_readings
title: Word in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Word160.lean and its original source and build records.
statement: Establishes word results for serial rectangle readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheWordForSerialRectangleReadings

set_option autoImplicit false

namespace Seeker.Word160

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open Seeker.Trial142 (context tick uniqueEnd)

theorem firstMake (s : StQ (context 13)) (h : runsQO Receiver148.make s) :
    Executes stepQO recordFirst s (actQO Receiver148.make s) := by
  have lit : runsQO Receiver148.read (actQO Receiver148.make s) := by
    change Function.update s.1.1.1 Receiver148.detectorKey true Receiver148.detectorKey = true
    exact Function.update_self ..
  exact ⟨_,⟨h,rfl⟩,_,⟨lit,rfl⟩,rfl⟩

theorem transferRuns (r : Route) (t : StQ (context 13)) :
    Executes stepQO (transfer r) t (arrived r t) := by
  cases r with
  | near => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  | across => exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem scanRuns (r : Route) (s : StQ (context 14)) (h : runsQO (pick r) s) :
    Executes stepQO (scan r) s (atSecond r s) :=
  ⟨_,⟨h,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem different (r : Route) : Receiver148.detectorKey ≠ detectorKey r := by
  cases r <;> decide

theorem closeIff (r : Route) (s : StQ (context 19))
    (firstBit : s.1.1.1 Receiver148.detectorKey = true) (y : StQ gTwo) :
    Executes stepQO (closing r) s y ↔ runsQO (make r) s ∧ y = terminal r s := by
  constructor
  · rintro ⟨_,⟨active,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨active,rfl⟩
  · rintro ⟨active,rfl⟩
    have newBit : runsQO (read r) (actQO (make r) s) := Function.update_self ..
    have oldBit : runsQO Receiver148.read (actQO (make r) s) := by
      change Function.update s.1.1.1 (detectorKey r) true Receiver148.detectorKey = true
      rw [Function.update_of_ne (different r)]
      exact firstBit
    exact ⟨_,⟨active,rfl⟩,_,⟨newBit,rfl⟩,_,⟨oldBit,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

end Seeker.Word160
