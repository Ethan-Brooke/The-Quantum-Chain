/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_the_opposite_making_erases_the_individual_split_on_the_two_balanced_routes
title: The lower making executes on all three fields and erases both decompositions of the balanced sum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The lower making executes on all three fields and erases both decompositions of the balanced sum. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_flights_execute_with_the_first_way_still_at_the_hub
import Theorems.Thm_APFSeeker_the_upper_making_reads_both_actual_incoming_contributions_and_nothing_else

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

theorem lowerRow (b : Option Bool) :
    TwoWays.gainSecond false (two (wave b) hub fifthPlace) = atom 0 (-(64 + near b)) 0 0 ∧
    TwoWays.secondOpen false (two (wave b) hub fifthPlace) := by
  unfold TwoWays.secondOpen MarkWorld.SideOpen
  rcases b with _|(_|_) <;> decide +kernel

theorem lowerProject (b : Option Bool) :
    madeF false fifthPlace false (two (wave b)) = lowerNum b := by
  funext p q
  simp only [madeF,TwoWaysGrid.madeSecondF,lowerNum,onlyAtJ]
  by_cases a : p = hub
  · subst p
    rw [(lowerRow b).1]
    simp only [true_and]
  · rw [emptyElse b a]
    simp only [a,false_and,if_false]
    split <;> rfl

theorem lowerRun (b : Option Bool) : Executes step makeLap (arrival b) (lowerEnd b) := by
  let t : St atTwo := ((source.1.1,two (wave b)),source.2)
  let u : St atTwo := ((source.1.1,madeF false fifthPlace false (two (wave b))),source.2)
  have a : Executes step short (arrival b) t := ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have m : step atTwo atTwo (.grid _ (.mk (0,2) false fifthPlace false)) t u :=
    ⟨⟨hub,(lowerRow b).2⟩,Prod.ext (Prod.ext fifthOn.symm rfl) rfl⟩
  exact (executes_append step short _ _ _).mpr
    ⟨t,a,u,m,u,⟨prevPaid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem downExact (b : Option Bool) :
    lowerEnd b = carry source (tickSecond 0 (lowerNum b)) := by
  rw [lowerEnd,sideWave,lowerProject]

theorem sameBalanced : lowerEnd (some false) = lowerEnd (some true) := by
  rw [downExact,downExact]
  rfl

theorem noMember (f : Room → Num4) :
    ¬ ∀ b, f (lowerEnd (some b)) = (members (wave (some b))).1 ∨
      f (lowerEnd (some b)) = (members (wave (some b))).2 := by
  intro h
  have a := h false
  have c := h true
  rw [sameBalanced,splits.2.2] at a
  rw [splits.2.1] at c
  rcases a with a|a <;> rw [a] at c <;> exact absurd c (by decide)

end Seeker.Fixed204
