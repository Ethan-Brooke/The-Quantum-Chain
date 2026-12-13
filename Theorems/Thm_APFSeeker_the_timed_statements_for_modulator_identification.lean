/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_timed_statements_for_modulator_identification
title: Timed in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Timed150.lean and its original source and build records.
statement: For the second output the first difference is at update two, under the same switched input.
-/
import Definitions.Def_APFSeeker_TheTimedForModulatorIdentification

set_option autoImplicit false

open LawsOfForm APFOne

open Seeker.Dispatch (Room)

open Seeker.Domain089 (context89)

open Seeker.Interface149 (eight input)

open Seeker.Split150 (mid)

namespace Seeker.Timed150

theorem rawGate (k : Fin 2) (g : Fin 8) (s : Room) :
    value (s.2.2 (j k g)) = (context89 s.2 k).2 g := by
  fin_cases k <;> rfl

/-- The listed cells stay literally as drawn at the sampling cut. -/
theorem midOwn (k : Fin 2) (s : Room) : (mid k s).2.1 = s.2.1 := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem midPorts (k : Fin 2) (s : Room) (phase : context89 s.2 k = (input 0, eight 0)) :
    value ((mid k s).2.2 (j k 3)) = true ∧ value ((mid k s).2.2 (j k 7)) = false := by
  rw [rawGate, rawGate, Split150.midReading, phase]
  decide +kernel

theorem finalPort (k : Fin 2) (s : Room) (phase : context89 s.2 k = (input 0, eight 0)) :
    value ((Knock132.after k s).2.2 (j k 7)) = true := by
  rw [rawGate, ← Split150.endpoint, Split150.tickReading, Split150.tickReading, Split150.midReading, phase]
  decide +kernel

/-- Both ports on the explicit seven-gate comparator use the dictionary of packet 149. -/
theorem sevenMid :
    History149.sevenBits (settle ExactFour149.step true 2 (ExactFour149.held 0)) = (true,true) := by
  decide +kernel

/-- For the second output the first difference is at update two, under the same switched input. -/
theorem firstDisagree :
    (∀ n : Fin 2, settle eightStep true n.val (eight 0) 7 =
      settle ExactFour149.step true n.val (ExactFour149.held 0) 0) ∧
    settle eightStep true 2 (eight 0) 7 ≠ settle ExactFour149.step true 2 (ExactFour149.held 0) 0 := by
  decide +kernel

end Seeker.Timed150
