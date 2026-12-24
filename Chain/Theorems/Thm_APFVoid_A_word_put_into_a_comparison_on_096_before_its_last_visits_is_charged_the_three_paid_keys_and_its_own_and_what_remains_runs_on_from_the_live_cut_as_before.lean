/-
name: APFVoid_A_word_put_into_a_comparison_on_096_before_its_last_visits_is_charged_the_three_paid_keys_and_its_own_and_what_remains_runs_on_from_the_live_cut_as_before
title: A word put into a comparison on 096 before its last visits is charged the three paid keys and its own, and what remains runs on from the live cut as before
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 price, exit.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AComparisonWithAWordPutInBeforeItsLastVisits
import Theorems.Thm_APFVoid_At_a_budget_of_three_no_paid_continuation_tells_one_live_comparison_on_096_from_another_and_a_word_on_the_three_paid_keys_that_writes_on_the_grid_leaves_them_alike
import Theorems.Thm_APFVoid_The_visits_that_remain_and_the_finish_move_the_field_by_laps_alone_and_cost_no_key_beyond_the_three_that_are_paid_so_an_interrupted_comparison_ends_as_the_whole_one_does
import Definitions.Def_APFVoid_TheVisitsThatRemainWithTheFinishAndTheLapsTheyMake

set_option autoImplicit false

noncomputable section

namespace Astra.Insert051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Tail051 (move)

open Live051 (mid)

theorem price (p q : Tape) (w : W) : charge (insert w p q) = keys ∪ charge w := by
  rw [insert,charge_append,charge_append,Live051.paid,←Finset.union_assoc]
  exact Finset.union_eq_left.mpr (Finset.Subset.trans (Tail051.cost q) Finset.subset_union_left)

/-- The same physical suffix executes from the normalized live cut. -/
theorem exit (p q : Tape) :
    Executes step (move q) (mid p) (finalRoom ((q++p).map cell)) := by
  have there : InClass 1 gTwo source ⟨gTwo,(play p).append (move q)⟩ := by
    rw [Tail051.word]
    exact (Lone096.paid _).2.1
  obtain ⟨y,h⟩ := ((Live051.test _ _ three.ge _).mp there).1
  obtain ⟨F,a,_⟩ := Tail051.finishMoves q
  have ex := (Lone096.endAt (q++p)).1
  rw [←Tail051.word] at ex
  obtain ⟨t,x,k⟩ := (executes_append step _ _ _ _).mp ex
  obtain ⟨s,r,_⟩ := Live051.track p
  have eq : t.1=(mid p).1 :=
    (congrArg Prod.fst ((Seeker.Pair083.reached83 _ x).symm.trans
      (Seeker.Pair083.reached83 _ r.1))).trans r.2.2.1
  have g := (a k).1
  rw [eq] at g
  have b : y.2=EmissionMultiplicity.kept.2 := by
    obtain ⟨z,_,f⟩ := (executes_append step _ _ _ _).mp h
    rw [((LineWire096.endTest _ _).mp f).2]
  have j : y=finalRoom ((q++p).map cell) :=
    Prod.ext ((a h).1.trans g.symm) (b.trans (ContactRun096.booked _).symm)
  exact j ▸ h

end Astra.Insert051
