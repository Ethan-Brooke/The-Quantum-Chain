/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_unfiltered_hops_keep_the_three_original_keys_and_recording_both_directions_costs_five
title: Before testing no keys are added and recording the two separate directions needs one fresh key each
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Before testing no keys are added and recording the two separate directions needs one fresh key each. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_unmeasured_moves_run_in_either_order_and_the_clocks_finish_without_another_key

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem chargeOnce (a : Bool) : charge (singleTest a) = {key true a} := by
  simp [singleTest,takeSide,check,Word.single,charge,keptByFragments,keptFrag,
    TiedGrid.kf,inlE,key,entry]

theorem chargeBoth (a b : Bool) :
    charge (test a b) = {key false b,key true a} := by
  rw [test,charge_append,chargeOnce]
  have h : charge (readBoth a b) = {key false b,key true a} := by
    simp [readBoth,takeSide,check,Word.single,charge,keptByFragments,keptFrag,
      TiedGrid.kf,inlE,key,entry]
  rw [h]
  exact Finset.union_eq_right.mpr (by simp)

theorem charges (a b : Bool) :
    charge (once a) = four a ∧ charge (twice a b) = five a b := by
  simp only [once,twice,charge_append,launchCost,chargeOnce,chargeBoth,
    (finish here).2,Finset.union_empty]
  constructor <;> ext r <;>
    simp only [four,five,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton] <;> tauto

theorem fresh (w a : Bool) : key w a ∉ keys ∧ here.1.1 (entry w a) = false := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  constructor
  · cases w <;> cases a <;> decide
  · change decide (entry w a = TiedGrid.pairRec (0,0) site false) = false
    exact decide_eq_false (by intro e; cases e)

theorem basic : calibration gTwo keys = 3 := by
  rw [← Coupling.cost.2.1]
  exact Coupling.cost.2.2

theorem counts (a b : Bool) :
    calibration gTwo (four a) = 4 ∧ calibration gTwo (five a b) = 5 := by
  have h : key false b ∉ four a := by
    rw [four,Finset.mem_insert]
    exact fun u => u.elim (by intro e; cases e) (fresh false b).1
  have t := basic
  change (keys.card : NNReal) = 3 at t
  change ((four a).card : NNReal) = 4 ∧ ((insert (key false b) (four a)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem h,four,Finset.card_insert_of_notMem (fresh true a).1]
  push_cast
  rw [t]
  norm_num

end Seeker.Fork240
