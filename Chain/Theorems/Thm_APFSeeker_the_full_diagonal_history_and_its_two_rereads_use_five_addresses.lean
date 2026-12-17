/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_full_diagonal_history_and_its_two_rereads_use_five_addresses
title: Returning to the diagonal and reading both homes again uses exactly five keys over the whole history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Returning to the diagonal and reading both homes again uses exactly five keys over the whole history. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheDiagonalVisitAndTheTwoServedHomesAroundOneMidpoint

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

theorem free :
    charge first = ∅ ∧ charge Coupling.three = ∅ ∧ charge nine = ∅ ∧ charge hop = ∅ := by
  simp [hop,nine,first,Coupling.three,charge,Word.append,keptByFragments,keptFrag,TiedGrid.kf]

theorem serviceCharge (p : V3) :
    charge (visit p) = resource gTwo (pKeepTwo p).val := by
  rw [visit,charge_append,free.2.2.2,Finset.empty_union]
  exact bill_at_every_phase 0 p

theorem pairCost (p : V3) : charge (checkAt p) = {extra p} := by
  simp [checkAt,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,pairKey,extra]

theorem atCutCost : charge untilCut = fiveKeys := by
  rw [untilCut,charge_append,charge_append,free.2.2.1,Finset.union_empty,pairReads,charge_append,
    pairCost,pairCost,path,charge_append,charge_append,charge_append,serviceCharge,serviceCharge,
    Coupling.cost.2.1,fiveKeys]
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl]
  simp only [ServingMotion.original_records,Finset.map_singleton]
  ext r
  simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
  simp only [extra,pairKey,inlE,Function.Embedding.coeFn_mk]
  tauto

theorem doneCost : charge allDone = fiveKeys := by
  rw [allDone,charge_append,atCutCost,free.2.1,Finset.union_empty]

theorem price : calibration gTwo fiveKeys = 5 := by
  rw [fiveKeys,show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  change ((Finset.card _) : NNReal) = 5
  rw [show Finset.card (insert (extra hub) (insert (extra north)
    (({TiedGrid.pairRec (0,0) site false} : Finset TiedGrid.Rc).map (inlE gTwo) ∪
      (Finset.univ : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1))).map (inrE gTwo)))) = 5 by decide]
  norm_num

end Seeker.Clock200
