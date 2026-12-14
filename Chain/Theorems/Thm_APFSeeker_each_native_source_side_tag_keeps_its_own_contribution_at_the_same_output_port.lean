/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_each_native_source_side_tag_keeps_its_own_contribution_at_the_same_output_port
title: Either actual source-side tag carries its signed contribution to the same output port
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5, the original two-way grid, B06 service, and the reached field of flight 134.
statement: The tagged source, exact original flight and native reread separate both contributions, with the original carried task and five-address whole bill.
-/
import Definitions.Def_APFSeeker_TheHomeSideTagBeforeTheOriginalFourLapFlight
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)
namespace Seeker.SourceTag135

theorem opens (s : Bool) : TwoWaysGrid.openFirstAt site s home.1.2 := by
  refine ⟨site,?_⟩
  rw [show home.1.2 = _ from PhaseTest134.originalInput]
  cases s <;> simp [Field134.input,TwoWaysGrid.onlyAtJ,TwoWays.firstOpen]

theorem actualInput (s : Bool) : (tagged s).1.2 =
    if s then Field134.input 8 (-8) 0 0 else Field134.input 0 0 8 8 := by
  change TwoWaysGrid.madeFirstF site s home.1.2 = _
  rw [show home.1.2 = _ from PhaseTest134.originalInput]
  cases s <;> funext p q <;> by_cases h : p = site <;> by_cases k : q = site <;>
    simp [h,k,Field134.input,TwoWaysGrid.madeFirstF,TwoWaysGrid.onlyAtJ,TwoWays.gainFirst,
      TwoWaysGrid.zeroJ]

theorem contribution (s : Bool) : Field134.port (atPort s).1.2 =
    if s then (-256,256) else (-768,-768) := by
  change Field134.port (NativeFlight134.endRoom (tagged s)).1.2 = _
  rw [PhaseTest134.reachedField,actualInput]
  cases s
  · exact (Field134.twoPorts 0 0 8 8).1
  · exact (Field134.twoPorts 8 (-8) 0 0).1

theorem addBack :
    NativeFlight134.number (Field134.port (atPort true).1.2) +
    NativeFlight134.number (Field134.port (atPort false).1.2) =
    NativeFlight134.number (Field134.port (NativeFlight134.endRoom home).1.2) := by
  rw [contribution,contribution,CountedCrossing134.measuredPair.1]
  decide

theorem fresh (s : Bool) : Close124.key site s ∉ insert Match128.key keys ∧
    home.1.1 (Close124.entry site s) = false := by
  constructor
  · rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    simp [Close124.key,Close124.entry,Match128.key,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt]
  · change (Function.update (Function.update (fun _ => false) Match128.entry true) (pairKey site) true)
      (Close124.entry site s) = false
    cases s <;> decide

theorem tagBook (s : Bool) :
    (atPort s).1.1 (Close124.entry site s) = true ∧
    (atPort s).1.1 (Close124.entry site (!s)) = false := by
  constructor
  · exact (Close124.retains site site s home).1
  · change Function.update home.1.1 (Close124.entry site s) true (Close124.entry site (!s)) = false
    rw [Function.update_of_ne (by cases s <;> decide : Close124.entry site (!s) ≠ Close124.entry site s)]
    exact (fresh (!s)).2

theorem charged (s : Bool) : charge (word s) = paid s ∧ calibration gTwo (paid s) = 5 := by
  have d : charge (readBack s) = {Close124.key site s} := by
    simp [readBack,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,Close124.key,Close124.entry,inlE]
  constructor
  · rw [word,charge_append,charge_append,charge_append,Run128.chargeAll,Close124.price,
        NativeFlight134.freeFlight,d,Finset.union_empty,Finset.union_singleton,Finset.union_singleton,
        Finset.insert_idem]
  · have h := Run128.sizeAll
    rw [Run128.chargeAll] at h
    change ((insert Match128.key keys).card : NNReal) = 4 at h
    change ((insert (Close124.key site s) (insert Match128.key keys)).card : NNReal) = 5
    rw [Finset.card_insert_of_notMem (fresh s).1,Nat.cast_add,h]
    norm_num

end Seeker.SourceTag135
