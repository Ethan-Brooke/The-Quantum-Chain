/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_the_common_second_way_making_loses_the_arrivals_under_both_first_way_timings
title: One fixed making removes the alternative splits after both live first-way shapes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: One fixed making removes the alternative splits after both live first-way shapes. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_original_second_way_arrival_carries_the_first_way_to_the_join

set_option autoImplicit false

namespace Seeker.Joint203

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

open APFPaper6.TwoWaysGrid
  (the_rule_for_the_second_way_carries_a_pair_as_a_pair
   what_the_second_way_can_gain_on_a_pair_of_fields a_making_by_the_second_way_on_a_pair_of_fields)

theorem joinStep (e b : Bool) :
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (entry e b) (joining e b) := by
  have h := the_rule_for_the_second_way_carries_a_pair_as_a_pair 1 (shape e) (inbound b)
  exact ⟨trivial,Prod.ext (Prod.ext rfl h.symm) rfl⟩

theorem erase (e b : Bool) :
    Executes step makeLap (entry e b) (finish e) := by
  let x : St atTwo := ((book.1.1,pairF (shape e) (lastRow b)),book.2)
  let y : St atTwo := ((book.1.1,pairF (shape e) storedWave),book.2)
  have z := the_rule_for_the_second_way_carries_a_pair_as_a_pair 2 (shape e) (row b)
  have shortRun : Executes step short (entry e b) x :=
    ⟨_,joinStep e b,x,⟨trivial,Prod.ext (Prod.ext rfl z.symm) rfl⟩,rfl⟩
  have h : MarkWorld.SideOpen false (lastRow b fifthPlace) := by
    rw [atEdge]; exact Or.inr (by decide)
  have o := (what_the_second_way_can_gain_on_a_pair_of_fields fifthPlace false (shape e)
      (lastRow b)).mpr ⟨⟨site,nonemptyOne e⟩,h⟩
  have k := a_making_by_the_second_way_on_a_pair_of_fields fifthPlace false (shape e) (lastRow b)
  rw [atEdge] at k
  have u : Function.update book.1.1 fifthKey true = book.1.1 := by
    funext j
    by_cases a : j = fifthKey
    · rw [a,Function.update_self,keepP]
    exact Function.update_of_ne a ..
  have m : step atTwo atTwo (.grid _ (.mk (0,2) false fifthPlace false)) x y :=
    ⟨o,Prod.ext (Prod.ext u.symm k.symm) rfl⟩
  have endStep := the_rule_for_the_second_way_carries_a_pair_as_a_pair 0 (shape e) storedWave
  unfold makeLap
  exact (executes_append step short _ _ _).mpr
    ⟨x,shortRun,y,m,y,⟨keepP,rfl⟩,_,⟨trivial,rfl⟩,Prod.ext (Prod.ext rfl endStep) rfl⟩

theorem routeRun {s : Bool} (e b : Bool) (h : Executes step Coupling.trial (launch s) s0) :
    Executes step (route e b) (launch s) (finish e) :=
  (executes_append step _ _ _ _).mpr ⟨_,arrivals e b h,erase e b⟩

end Seeker.Joint203
