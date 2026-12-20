/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_one_fresh_joint_entry_reads_the_relative_sign_with_a_four_address_history
title: One positive pair making and its reread separate the two source pairings at four addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: One positive pair making and its reread separate the two source pairings at four addresses. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_later_tests_charge_only_their_own_new_keys_and_keep_the_entire_serving_task
import Definitions.Def_APFSeeker_TheClockReflectionAndTheSinglePairProbeOfTheJoinedOutput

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

theorem extraFresh : (Sum.inl extra : Rec gTwo) ∉ keys ∧ here.1.1 extra = false := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  constructor
  · decide
  · change decide (extra = TiedGrid.pairRec (0,0) site false) = false
    decide

theorem probeCharge : charge readout = fourKeys ∧ calibration gTwo fourKeys = 4 := by
  have p : charge probe = {Sum.inl extra} := by
    simp [probe,hit,echo,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,extra]
  constructor
  · rw [readout,charge_append,charge_append,launchCost,p,(finish here).2,
      Finset.union_empty,Finset.union_comm,Finset.singleton_union]
    rfl
  · change ((insert (Sum.inl extra) keys).card : NNReal) = 4
    rw [Finset.card_insert_of_notMem extraFresh.1]
    have h : (keys.card : NNReal) = 3 := basic
    push_cast
    rw [h]
    norm_num

theorem echoOn (s : St both) : (act hit s).1.1 extra = true :=
  by
    change Function.update s.1.1 extra true extra = true
    exact Function.update_self ..

theorem pairGate (s : St both) (a b c d : ℤ) (h : s.1.2 = mix (seed a b c d)) :
    runs hit s ↔ ¬ (c = -a ∧ d = -b) := by
  change TwoWaysGrid.gainPair true (s.1.2 (pos true) (pos true)) ≠ zeroJ ↔ _
  rw [h,(mixedLaw a b c d).1]
  simp [TwoWaysGrid.gainPair,zeroJ]
  omega

theorem admitsReadout {x y : Room} (h : Executes step Coupling.trial x y) :
    (∃ z, Executes step readout x z) ↔ runs hit (joined y) := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨t,r,_⟩ := (executes_append step _ _ _ _).mp e
    obtain ⟨s,f,v⟩ := (executes_append step _ _ _ _).mp r
    have eq := (Pair083.reached83 _ f).symm.trans (Pair083.reached83 _ (launchRun h))
    subst s
    obtain ⟨_,r,_⟩ := v
    exact r.1
  · intro yes
    have e : Executes step probe (joined y) (act hit (joined y)) :=
      ⟨_,⟨yes,rfl⟩,_,⟨echoOn _,rfl⟩,rfl⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,launchRun h,e⟩,(finish _).1⟩⟩

theorem singleGate (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    InClass C gTwo (cross i j) ⟨gTwo,readout⟩ ↔ i ≠ j ∧ 4 ≤ cap C gTwo := by
  have h := (runProducts C hc hr i j).2.2.1
  have f := congrArg mix (sameFieldInputs C hc hr i j).1
  change ((∃ z, Executes step readout (cross i j) z) ∧ calibration gTwo (charge readout) ≤ _) ↔ _
  rw [admitsReadout h,probeCharge.1,probeCharge.2,pairGate _ _ _ _ _ f]
  by_cases he : i = j <;> simp [he]

theorem freshRecord (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) (diff : i ≠ j) :
    let x := cross i j
    let s := joined (ready x)
    let z := endRoom (act hit s)
    s.1.1 extra = false ∧ z.1.1 extra = true ∧
    Executes step probe s (act hit s) ∧ history C hr x readout z fourKeys 4 := by
  intro x s z
  obtain ⟨_,_,h,ok,_⟩ := runProducts C hc hr i j
  have f := congrArg mix (sameFieldInputs C hc hr i j).1
  have yes : runs hit s := (pairGate s _ _ _ _ f).mpr (by simp [diff])
  have e : Executes step probe s (act hit s) := ⟨_,⟨yes,rfl⟩,_,⟨echoOn _,rfl⟩,rfl⟩
  have all : Executes step readout x z :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,launchRun h,e⟩,(finish _).1⟩
  have task : Return.satisfies C hr z := by
    refine keptTask C hr _ z ok ?_ rfl
    change Function.update s.1.1 extra true (TiedGrid.pairRec (0,0) site false) = s.1.1 (TiedGrid.pairRec (0,0) site false)
    rw [Function.update_of_ne (by decide : TiedGrid.pairRec (0,0) site false ≠ extra)]
  have blank : s.1.1 extra = false := by
    change (ready (cross i j)).1.1 extra = false
    rw [(sameFieldInputs C hc hr i j).2.1]
    exact extraFresh.2
  exact ⟨blank,echoOn s,e,all,task,probeCharge.1,
    Relative225.price C _ _ _ all _ probeCharge.1 _ probeCharge.2⟩

end Seeker.Fork240
