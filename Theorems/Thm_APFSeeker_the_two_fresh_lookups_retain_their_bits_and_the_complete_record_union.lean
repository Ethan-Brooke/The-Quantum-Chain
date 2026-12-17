/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_the_two_fresh_lookups_retain_their_bits_and_the_complete_record_union
title: The record of the selected row and the fresh outlet record are reread with their full bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: The record of the selected row and the fresh outlet record are reread with their full bill. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_admitted_three_key_flight_reaches_both_counted_places_and_completes_the_task
import Theorems.Thm_APFSeeker_each_full_row_and_forward_receiver_word_has_just_two_fresh_addresses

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

theorem kept (a b : Bool) :
    runsQO (readRow a) (afterRow a) ∧ runsQO (reread b) (posted a b) ∧
    (received a b).1.1.1 (rowTag a) = true ∧
    (received a b).1.1.1 (faceTag b) = true := by
  have x : Function.update ten.1.1.1 (rowTag a) true (rowTag a) = true := Function.update_self ..
  have y : Function.update (afterRow a).1.1.1 (faceTag b) true (faceTag b) = true :=
    Function.update_self ..
  refine ⟨x,y,?_,y⟩
  change Function.update (afterRow a).1.1.1 (faceTag b) true (rowTag a) = true
  rw [Function.update_of_ne (different a b)]
  exact x

theorem wholeCost (a b : Bool) :
    charge (observed a b) = insert (rowKey a) (insert (faceKey b) keys) ∧
    calibration gTwo (charge (observed a b)) = 5 ∧
    ∀ ε : NNReal, Price086.bill86 ε (observed a b) = 5*ε := by
  obtain ⟨_,_,r,f,d⟩ := fresh a b
  have v : charge (observed a b) = insert (rowKey a) (insert (faceKey b) keys) := by
    refine (charge_append (h := atY) stem (branch a b)).trans ?_
    refine (congrArg₂ (fun u v : Finset (Rec gTwo) => u ∪ v) paid.1 (newKeys a b)).trans ?_
    rw [Finset.union_comm,Finset.insert_union,
      Finset.singleton_union]
  have size : keys.card = 3 := by
    have t := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at t
    exact_mod_cast t
  have u : rowKey a ∉ insert (faceKey b) keys := by simp [d,r]
  have c : calibration gTwo (charge (observed a b)) = 5 := by
    change ((charge (observed a b)).card : NNReal) = 5
    rw [v,Finset.card_insert_of_notMem u,Finset.card_insert_of_notMem f,size]
    norm_num
  exact ⟨v,c,fun ε => by unfold Price086.bill86; rw [c,mul_comm]⟩

end

end Seeker.Join219
