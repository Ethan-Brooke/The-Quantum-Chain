/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_two_filters_and_common_tube_detector_use_distinct_addresses
title: Either selection adds a fourth address and the joint detector uses a fifth one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Either selection adds a fourth address and the joint detector uses a fifth one. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_leg_of_the_linked_flight_has_its_literal_tick_and_book

set_option autoImplicit false

namespace Seeker.Tube226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)
open Seeker.Trial142 (clock tick)
open APFPaper6.TwoWays (Joint2 firstOpen gainFirst)
open Seeker.Native142 (slice)

theorem keysOf (p : V3) (a : Bool) :
    charge (get p a) = {key p a} ∧ key p a ∉ keys := by
  constructor
  · simp [get,charge,make,read,Word.single,keptByFragments,keptFrag,TiedGrid.kf,key,entry,
      inlE,context,clock]
  · rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    simp [key,entry,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]

theorem new (a : Bool) : key pickup false ∉ four a := by
  rw [four,Finset.mem_insert]
  exact not_or.mpr ⟨by cases a <;> decide,(keysOf pickup false).2⟩

theorem totals (a : Bool) :
    calibration gTwo (four a) = 4 ∧ calibration gTwo (five a) = 5 := by
  have old := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at old
  have v : ((four a).card : NNReal) = 4 := by
    rw [four,Finset.card_insert_of_notMem (keysOf _ _).2,Nat.cast_add,old]
    norm_num
  refine ⟨v,?_⟩
  change ((insert _ (four a)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem (new a),Nat.cast_add,v]
  norm_num

theorem charges (k : Fin 2) (a : Bool) (h : charge (Knock132.wholeWord k) = keys) :
    charge (splitAt k) = keys ∧ charge (route k a) = four a ∧
    charge probe = {key pickup false} ∧ charge ((route k a).append probe) = five a := by
  have c : charge (splitAt k) = keys := by
    rw [splitAt,charge_append,h,Trial142.flightCharge,Finset.union_empty]
  have r := charge_append (branch k a) (fly 1 5)
  rw [(travel 1 5 (here k)).2.1,Finset.union_empty,branch,charge_append (splitAt k) (get (loc a) a),c,
    (keysOf _ _).1,Finset.union_comm,Finset.singleton_union] at r
  have y : charge (route k a) = four a := r
  have p := charge_append ((flight 1).append (get pickup false)) (fly 1 2)
  rw [(travel 1 2 (here k)).2.1,Finset.union_empty,charge_append (flight 1) (get pickup false),Trial142.flightCharge,
    Finset.empty_union,(keysOf _ _).1] at p
  have t : charge probe = {key pickup false} := p
  refine ⟨c,y,t,?_⟩
  rw [charge_append,y,t,Finset.union_comm,Finset.singleton_union]
  rfl

theorem price (C : NNReal) (w : Word Fr gTwo gTwo) {x z : StQ gTwo}
    (e : Executes stepQO w x z) (P : Finset (Rec gTwo)) (n : NNReal)
    (p : charge w = P) (h : calibration gTwo P = n) :
    (∀ ε, bill86 ε w = n * ε) ∧ (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ n ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t), InClassQO C gTwo x ⟨t,w.append v⟩ ↔
      (∃ y, Executes stepQO v z y) ∧ calibration gTwo (P ∪ charge v) ≤ cap C gTwo := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [p,h,mul_comm]
  · change ((∃ y, Executes stepQO w x y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [p,h,and_iff_right ⟨_,e⟩]
  · intro t v
    rw [Trial142.suffix C w e v,p]

end Seeker.Tube226
