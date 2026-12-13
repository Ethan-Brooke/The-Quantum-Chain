/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheTraceForModulatorIdentification
title: Trace in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Trace150.lean and its original source and build records.
statement: Calibrated positive tests of fixed polarities in list order, reusing the same one listed scratch form.
-/
import Theorems.Thm_APFSeeker_the_timed_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_tap_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_identify_statements_for_modulator_identification

set_option autoImplicit false

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Interface149 (Phase input eight)

open Seeker.Split150 (feedback tick)

open Seeker.Identify150 (switched)

open Seeker.Return (satisfies)

namespace Seeker.Trace150

abbrev LocalWord := Word Fr gTwo gTwo

/-- Raw bypass cut, with one feedback followed by n primitive updates. -/
def cut (k : Fin 2) (s : Room) : Nat → Room
  | 0 => act (feedback k) s
  | n+1 => act (tick k) (cut k s n)

/-- Expected gate readings, fixed by the selected initial phase and the cut number. -/
def expected (p : Phase) (n : Nat) : Fin 8 → Bool :=
  settle eightStep (switched p) n (eight p)

/-- Calibrated positive tests of fixed polarities in list order, reusing the
same one listed scratch form. -/
def scan (k : Fin 2) (bits : Fin 8 → Bool) (scratch : Form) : List (Fin 8) → LocalWord
  | [] => .nil _
  | g :: gs => (Tap150.calibrated (Timed150.j k g) (bits g) scratch).append (scan k bits scratch gs)

def gates : List (Fin 8) := List.finRange 8

def trace (k : Fin 2) (p : Phase) (scratch : Form) : Nat → LocalWord
  | 0 => .single (feedback k)
  | n+1 => (trace k p scratch n).append
      (.cons (tick k) (scan k (expected p (n+1)) scratch gates))

end Seeker.Trace150
