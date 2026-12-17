/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_seven_keys_for_both_inputs_and_eight_for_either_fresh_record
title: Seven keys prepare and carry both signals and each new port brings the total to eight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: Seven keys prepare and carry both signals and each new port brings the total to eight. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_flight_make_and_reread_of_one_column_has_exactly_one_address

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem setupCost : charge prepare = seven := by
  rw [prepare,charge_append,charge_append,charge_append,viaCost,checkCost,(First224.price true).1]
  ext k
  simp only [seven,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
  tauto

theorem carried (a : Bool) : key site a ∈ seven := by
  cases a
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))

theorem pathCost (a : Bool) : charge (path a) = seven := by
  rw [path,charge_append,charge_append,setupCost,checkCost,free,Finset.union_empty]
  exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (carried a))

theorem newAddress (d : Bool) : key (port d) d ∉ seven := by
  unfold seven five
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  cases d <;> decide

theorem testCost (a d : Bool) : charge (tested a d) = eight d := by
  rw [tested,charge_append,pathCost,offer,checkCost,Finset.union_comm,Finset.singleton_union]
  rfl

theorem sevenCount : calibration gTwo seven = 7 := by
  have p : key bend true ∉ five true := by
    unfold five
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide
  have h : key site false ∉ insert (key bend true) (five true) := by
    unfold five
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide
  have n := (First224.price true).2
  change (((five true).card : Nat) : NNReal) = 5 at n
  change ((seven.card : Nat) : NNReal) = 7
  rw [seven,Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem p]
  push_cast
  rw [n]
  norm_num

theorem eightCount (d : Bool) : calibration gTwo (eight d) = 8 := by
  have n := sevenCount
  change ((seven.card : Nat) : NNReal) = 7 at n
  change (((eight d).card : Nat) : NNReal) = 8
  rw [eight,Finset.card_insert_of_notMem (newAddress d)]
  push_cast
  rw [n]
  norm_num

end Seeker.Relative225
