/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_the_fifth_tick_keeps_the_number_while_the_two_members_exchange
title: At the fifth tick the upper sum agrees and its two raw members exchange
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: At the fifth tick the upper sum agrees and its two raw members exchange. Original supplied receiver only.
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

theorem atLight (b : Bool) :
    gather (four b).1.2 2 light ((five b).1.2 site light) := by
  apply localTick
  · cases b <;> unfold rawRows Raw <;> decide +kernel
  · cases b <;> unfold rawRows Raw <;> decide +kernel

theorem lightValue (b : Bool) :
    ((five b).1.2 site light).1 = ⟨0,-2,2,0⟩ := by
  cases b <;> decide +kernel

theorem exchange :
    (fromLight false splitA).1 = (fromLight true splitB).1 ∧
    (fromLight false splitB).1 = (fromLight true splitA).1 ∧
    (fromLight false splitA).1 ≠ (fromLight true splitA).1 ∧
    ((five false).1.2 site light).2 ≠ ((five true).1.2 site light).2 := by
  decide +kernel

theorem noOrderedDecoder :
    ¬ ∃ d : Num4 → Num4, ∀ b, d ((five b).1.2 site light).1 = (fromLight b splitA).1 := by
  rintro ⟨d,h⟩
  exact exchange.2.2.1 ((h false).symm.trans
    ((congrArg d ((lightValue false).trans (lightValue true).symm)).trans (h true)))

end Seeker.Neighbors199
