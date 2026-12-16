/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_the_sixth_tick_has_disjoint_canceling_pairs_on_the_two_original_launches
title: At the sixth tick disjoint raw pairs cancel in both rows before the home write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: At the sixth tick disjoint raw pairs cancel in both rows before the home write. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_next_native_tick_gathers_two_raw_readings_at_the_named_site

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

theorem atDark (b : Bool) :
    gather (five b).1.2 0 dark ((six b).1.2 site dark) := by
  apply localTick
  · cases b <;> unfold rawRows Raw <;> decide +kernel
  · cases b <;> unfold rawRows Raw <;> decide +kernel

theorem atZero (b : Bool) :
    (six b).1.2 site dark = zeroJ ∧
    (fromDark b splitA).1 ≠ (fromDark b splitB).1 ∧
    (fromDark b splitA).2 ≠ (fromDark b splitB).2 := by
  cases b <;> decide +kernel

theorem noCommonUpper :
    ∀ j k, belongs false j → belongs true k → j.1 ≠ k.1 := by
  rintro _ _ (rfl|rfl) (rfl|rfl) <;> decide +kernel

theorem phaseCheck :
    TwoWays.quarter (fromDark false splitA).1 = (fromDark true splitA).1 ∧
    TwoWays.quarter (fromDark false splitB).1 = (fromDark true splitB).1 := by
  decide +kernel

theorem homeDifference :
    (six false).1.2 site site ≠ (six true).1.2 site site := by
  decide +kernel

end Seeker.Neighbors199
