/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheCellsForMatchedCircuitTests
title: Cells in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Cells151.lean and its original source and build records.
statement: A finite continuation from this reached room includes the charge already paid.
-/
import Theorems.Thm_APFSeeker_the_result_statements_for_modulator_identification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch)

namespace Seeker.Cells151

/-- A finite continuation from this reached room includes the charge already paid. -/
def residual (C : NNReal) (s : Room) : WordFrom Fr gTwo → Prop :=
  fun u => (∃ z, Executes step u.2 s z) ∧ calibration gTwo (keys ∪ charge u.2) ≤ cap C gTwo

abbrev Cell := Fin 2 ⊕ Fin 18

def bit (s : Room) : Cell → Bool
  | .inl i => value (s.2.1 i)
  | .inr j => value (s.2.2 j)

def readCell : Cell → LocalWord
  | .inl i => .single (.marks (0,0) (.read APFMark.Inside.twoModulators i))
  | .inr j => Tap150.test j

end Seeker.Cells151
