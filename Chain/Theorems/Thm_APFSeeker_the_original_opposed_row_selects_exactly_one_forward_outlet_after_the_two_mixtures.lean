/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_the_original_opposed_row_selects_exactly_one_forward_outlet_after_the_two_mixtures
title: Either row can be kept and its forward pulse from the chosen outlet is live exactly on a match
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: Either row can be kept and its forward pulse from the chosen outlet is live exactly on a match. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_counted_eighth_turns_are_the_exact_native_outputs_for_every_joint_at_one_site
import Definitions.Def_APFSeeker_TheCommonArrivalAndTheTwoSerialReceiverTests

set_option autoImplicit false

namespace Seeker.Join219
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

theorem seen (b : Bool) :
    ten.1.1.2 site (port b) = rowsOf (mix (sense (port b))) origin := by
  cases b
  · exact (twin origin).2
  · exact (twin origin).1

theorem canSelect (a : Bool) : runsQO (selectRowAt a) ten := by
  change TwoWaysGrid.openFirstAt site a ten.1.1.2
  refine ⟨port true,?_⟩
  rw [seen]
  cases a <;> change _ ≠ _ <;> decide

theorem directional (a b : Bool) (p : V3) :
    TwoWays.secondOpen true ((probing a).1.1.2 p (place b)) ↔ p = site ∧ a = b := by
  have h : behind 2 (place b) = port b := by cases b <;> rfl
  have z : table 2 (port b) = 0 := by cases b <;> rfl
  change TwoWays.secondOpen true (tickSecondThrough 2 (table 2)
    (TwoWaysGrid.madeFirstF site a ten.1.1.2) p (place b)) ↔ _
  simp only [TwoWays.secondOpen,MarkWorld.SideOpen,tickSecondThrough,tickThrough,trueFrom,
    h,z,TwoWaysGrid.madeFirstF,seen]
  by_cases e : p = site
  · simp only [e,if_true,true_and]
    cases a <;> cases b <;> decide
  · simp only [e,if_false,false_and]
    decide

theorem switch (a b : Bool) : runsQO (detect b) (probing a) ↔ a = b := by
  change (∃ p, TwoWays.secondOpen true ((probing a).1.1.2 p (place b))) ↔ _
  simp only [directional,exists_eq_left]

end

end Seeker.Join219
