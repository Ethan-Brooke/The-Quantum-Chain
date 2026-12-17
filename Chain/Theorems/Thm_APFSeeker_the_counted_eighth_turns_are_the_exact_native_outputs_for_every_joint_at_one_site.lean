/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_the_counted_eighth_turns_are_the_exact_native_outputs_for_every_joint_at_one_site
title: The two opposite mixing matrices act on arbitrary incoming rows at a common time
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: The two opposite mixing matrices act on arbitrary incoming rows at a common time. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_basis_headings_arrive_together_at_opposite_counted_places
import Theorems.Thm_APFSeeker_the_ten_native_ticks_preserve_row_addition_and_the_common_quarter_turn
import Theorems.Thm_APFSeeker_the_first_basis_heading_also_reaches_the_negative_outlet
import Theorems.Thm_APFSeeker_the_second_basis_heading_reaches_the_positive_outlet
import Theorems.Thm_APFSeeker_the_second_basis_heading_also_reaches_the_negative_outlet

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

theorem byRows (p : V3) (s : ℤ) (a : stream one p = mix s one)
    (b : stream other p = mix s other) (v : Num4) : stream v p = mix s v := by
  have d : v = add4 (add4 (mult v.r one) (mult v.x (iTurn one)))
      (add4 (mult v.y other) (mult v.z (iTurn other))) := by
    ext <;> simp [add4,mult,one,other,APFSib.Links.iTurn_apply]
  conv_lhs => rw [d]
  simp only [adds,scale,quarter,a,b]
  ext <;> simp only [mix,mult,one,other,APFSib.Links.iTurn_apply,add4] <;> ring

theorem pairAt (J : Joint2) (q : V3) :
    both J site q = (stream J.1 q, stream J.2 q) := by
  have e : onlyAtJ site site J site = fun p => (enter J.1 p,enter J.2 p) := by
    funext p
    by_cases h : p = site <;> simp [onlyAtJ,enter,onlyAt,h,zeroJ]
  have h1 : (fun p => (onlyAtJ site site J site p).1) = enter J.1 := by rw [e]
  have h2 : (fun p => (onlyAtJ site site J site p).2) = enter J.2 := by rw [e]
  simp only [both,twiceQ,passage,tickSecondThrough,h1,h2,stream,roundOn,march]

theorem twin (J : Joint2) :
    both J site plus = rowsOf (mix (sense plus)) J ∧
    both J site minus = rowsOf (mix (sense minus)) J := by
  rw [pairAt,pairAt,count.1,count.2.1]
  simp only [byRows plus 1 leftPlus rightPlus,byRows minus (-1) leftMinus rightMinus,rowsOf,and_self]

end

end Seeker.Join219
