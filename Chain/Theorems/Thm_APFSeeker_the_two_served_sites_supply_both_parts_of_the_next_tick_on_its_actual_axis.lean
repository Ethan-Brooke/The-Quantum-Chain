/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_two_served_sites_supply_both_parts_of_the_next_tick_on_its_actual_axis
title: Both actual y neighbors yield nonzero contributions to the same next native tick with a common first coordinate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Both actual y neighbors yield nonzero contributions to the same next native tick with a common first coordinate. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_writers_and_both_rereads_run_on_the_same_original_history

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)

open APFSib.Links (trueFrom)
open APFSib.Undoing (splitA splitB Raw famSum)

theorem flanks :
    cut.1.2 hub site = (⟨0,8,-48,0⟩,⟨0,0,0,0⟩) ∧
    cut.1.2 hub north = (⟨-8,0,0,48⟩,⟨0,0,0,0⟩) := by
  change fly s3.1.2 hub site = _ ∧ fly s3.1.2 hub north = _
  rw [field3]
  decide +kernel

theorem gathers :
    behind 1 middle = site ∧ ahead 1 middle = north ∧
    nextRoom.1.2 hub middle = (⟨0,-40,40,0⟩,⟨0,0,0,0⟩) ∧
    (nextRoom.1.2 hub middle).1 = trueFrom
      (MarkWorld.relay (cut.1.2 hub site).1) (MarkWorld.relay (cut.1.2 hub north).1) := by
  have row : nextRoom.1.2 hub middle = (trueFrom
        (MarkWorld.relay (cut.1.2 hub site).1) (MarkWorld.relay (cut.1.2 hub north).1),
      trueFrom (MarkWorld.relay (cut.1.2 hub site).2) (MarkWorld.relay (cut.1.2 hub north).2)) := rfl
  refine ⟨rfl,rfl,?_,rfl⟩
  rw [row,flanks.1,flanks.2]
  rfl

theorem memberValues :
    let u := (cut.1.2 hub site).1
    let v := (cut.1.2 hub north).1
    let a := trueFrom (splitA u) (splitA v)
    let b := trueFrom (splitB u) (splitB v)
    a = ⟨0,8,-8,0⟩ ∧ b = ⟨0,-48,48,0⟩ ∧
    (nextRoom.1.2 hub middle).1 = famSum [a,b] ∧
    ¬ Raw u ∧ ¬ Raw v ∧ ¬ Raw a ∧ ¬ Raw b := by
  rw [gathers.2.2.1,flanks.1,flanks.2]
  unfold Raw
  decide +kernel

end Seeker.Clock200
