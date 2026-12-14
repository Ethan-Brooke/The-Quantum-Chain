/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheTrialForModulatorIdentification
title: Trial in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Trial150.lean and its original source and build records.
statement: Physical evidence for an entire successful typed word, including every future admission guard.
-/
import Theorems.Thm_APFSeeker_the_prepare_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_split_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_tap_statements_for_modulator_identification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Pair083 (named83 reached83)

open Seeker.Return (satisfies)

open Seeker.Prepare150 (knocks reached)

open Seeker.Split150 (pre mid)

open Seeker.Price086 (bill86)

namespace Seeker.Trial150

abbrev LocalWord := Word Fr gTwo gTwo

noncomputable abbrev home := afterService89 named83

noncomputable abbrev launch (b : Bool) := start site b named83

/-- An observation is inserted after two primitive updates of the same selected ring. -/
def before (k : Fin 2) (n : Nat) : LocalWord :=
  (serveThenSettle89.append (knocks k n)).append (pre k)

def history (k : Fin 2) (n : Nat) (observation : LocalWord) : LocalWord :=
  ((before k n).append observation).append (Split150.tail k)

/-- Physical evidence for an entire successful typed word, including every future admission guard. -/
def Complete (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (z : Room) : Prop :=
  Executes step w (launch b) z ∧ InClass C gTwo (launch b) ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
  charge w = keys ∧ (∀ ε : NNReal, bill86 ε w = 3 * ε) ∧
  ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo (launch b) ⟨t,w.append u⟩ ↔
    (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo

end Seeker.Trial150
