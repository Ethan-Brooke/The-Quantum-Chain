/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_the_three_flights_execute_with_the_first_way_still_at_the_hub
title: Reading or remaking a paid address executes with the identical whole book and both home rereads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: Reading or remaking a paid address executes with the identical whole book and both home rereads. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_second_way_making_and_both_old_keys_are_live_on_the_common_book

set_option autoImplicit false

namespace Seeker.Fixed204

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

theorem firstPart (m : Bool) :
    Executes step (short.append (.cons (fifth m) (.single (.grid _ (.tick2 (0,2))))))
      source (carry source (atSix m)) := by
  let x : St atTwo := ((source.1.1,atFive),source.2)
  have r : Executes step short source x := ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  apply (executes_append step _ _ _ _).mpr
  refine ⟨x,r,?_⟩
  cases m
  · exact ⟨x,⟨prevPaid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  let y : St atTwo := ((source.1.1,madeF false fifthPlace false atFive),source.2)
  have a : step atTwo atTwo (fifth true) x y := by
    refine ⟨⟨hub,canFilter⟩,?_⟩
    change y = ((Function.update source.1.1 fifthKey true,madeF false fifthPlace false atFive),source.2)
    rw [fifthOn]
    rfl
  exact ⟨y,a,_,⟨trivial,rfl⟩,rfl⟩

theorem betweenRun (b : Option Bool) : Executes step (between b) source (arrival b) := by
  have r := firstPart (b == some true)
  have k := pairPaid hub (Or.inr (Or.inr rfl))
  let z := carry source (atSix (b == some true))
  have last : Executes step (.cons (sixth (b == some false)) Coupling.three) z (arrival b) := by
    rcases b with _|(_|_)
    · exact ⟨z,⟨k,rfl⟩,lastLap _⟩
    · exact ⟨_,overwrite k canReset rfl,lastLap _⟩
    · exact ⟨z,⟨k,rfl⟩,lastLap _⟩
  exact (executes_append step (short.append (.cons (fifth (b == some true)) (.single (.grid _ (.tick2 (0,2)))))) (.cons (sixth (b == some false)) Coupling.three) _ _).mpr ⟨z,r,last⟩

theorem repeatBoth (b : Option Bool) : Executes step pairReads (arrival b) (arrival b) := by
  have a (p : V3) (h : src p) : Executes step (checkAt p) (arrival b) (arrival b) :=
    ⟨_,⟨pairPaid p h,rfl⟩,rfl⟩
  exact (executes_append step _ _ _ _).mpr
    ⟨_,a site (Or.inl rfl),a north (Or.inr (Or.inl rfl))⟩

theorem arrivalRun {s : Bool} (b : Option Bool) (h : Executes step Coupling.trial (launch s) s0) :
    Executes step (whole b) (launch s) (arrival b) := by
  have x := (executes_append step _ _ _ _).mpr ⟨ready,initial h,startedRun⟩
  have y := (executes_append step _ _ _ _).mpr ⟨source,x,betweenRun b⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,y,repeatBoth b⟩

end Seeker.Fixed204
