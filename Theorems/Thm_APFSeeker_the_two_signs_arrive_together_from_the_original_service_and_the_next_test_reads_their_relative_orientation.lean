/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_two_signs_arrive_together_from_the_original_service_and_the_next_test_reads_their_relative_orientation
title: The named served receiver produces both signs before either test and the whole paid words read their pairing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: The named served receiver produces both signs before either test and the whole paid words read their pairing. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_later_tests_charge_only_their_own_new_keys_and_keep_the_entire_serving_task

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

/-- The ordered second tick follows both contributions, before either detector. -/
theorem together :
    let F := (past (flatFinish named83)).1.2
    F site (pos true) = (⟨4,0,0,0⟩,⟨0,4,0,0⟩) ∧
    F site (pos false) = (⟨0,0,-4,0⟩,⟨0,0,0,4⟩) ∧
    here.1.2 = tickFirst 1 F ∧ here.1.2 = mix live := by
  intro F
  have eq : F = split live := congrArg split (served named83)
  exact ⟨eq ▸ (sourceLaw 0 (-4) 0 4).1,eq ▸ (sourceLaw 0 (-4) 0 4).2,rfl,carrier _⟩

theorem named240 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Bool) :
    let x := start k
    let y := flatFinish named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    step gTwo gTwo (TurnWriter.writer site) (flatCut k named83) (flatWrite named83) ∧
    Return.cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) y ∧
    history C hr x Coupling.trial y keys 3 ∧
    step _ _ out y (past y) ∧ step _ _ across (past y) here ∧
    Executes step launch x here ∧ charge launch = keys ∧
    InClass C gTwo x ⟨both,launch⟩ ∧
    history C hr x passive (endRoom here) keys 3 ∧
    (∀ p q, InClass C gTwo x ⟨gTwo,twice p q⟩ ↔ p ≠ q ∧ 5 ≤ cap C gTwo) ∧
    ∀ p, history C hr x (once p) (endRoom (first here p)) (four p) 4 ∧
      history C hr x (twice p (!p)) (endRoom (last here p (!p))) (five p (!p)) 5 ∧
      (last here p (!p)).1.1 (entry true p) = true ∧
      (last here p (!p)).1.1 (entry false (!p)) = true := by
  intro x y
  obtain ⟨member,proto,id,adm,h,write,cls,keeper,ok,cost,_⟩ := Homes223.original C hc hr k
  have pay : history C hr x Coupling.trial y keys 3 :=
    ⟨h,ok,cost,Relative225.price C _ _ _ h keys cost 3 basic⟩
  have l := onTrial C hc hr k
  have yes : InClass C gTwo x ⟨both,launch⟩ := by
    refine ⟨⟨here,l⟩,?_⟩
    change calibration gTwo (charge launch) ≤ _
    rw [launchCost,basic]
    exact capacity C hc
  have run (p : Bool) := acquired C hr h ok p (!p)
    ((options named83 p (!p)).mpr (by cases p <;> decide))
  refine ⟨member true,proto,id,adm,write,cls,keeper,pay,(freeHops y).1,
    (freeHops y).2.1,l,launchCost,yes,(run true).1,?_,fun p => (run p).2⟩
  intro p q
  exact (admission C h p q).trans (and_congr_left fun _ => options named83 p q)

/-- Re-pairing the supplied factors gives the opposite set of successful offers.
The two off-diagonal starts are controls, with no assertion of designated carrier identity. -/
theorem matching (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j p q : Bool) :
    let x := cross i j
    let y := ready x
    let s := joined y
    (InClass C gTwo x ⟨gTwo,twice p q⟩ ↔ ((p = q) ↔ i ≠ j) ∧ 5 ≤ cap C gTwo) ∧
    (((p = q) ↔ i ≠ j) →
      history C hr x passive (endRoom s) keys 3 ∧
      history C hr x (once p) (endRoom (first s p)) (four p) 4 ∧
      history C hr x (twice p q) (endRoom (last s p q)) (five p q) 5 ∧
      (last s p q).1.1 (entry true p) = true ∧ (last s p q).1.1 (entry false q) = true) := by
  intro x y s
  obtain ⟨_,_,e,ok,_⟩ := runProducts C hc hr i j
  constructor
  · unfold x
    rw [admission C e,relative C hc hr]
  · intro liveTest
    exact acquired C hr e ok p q ((relative C hc hr i j p q).mpr liveTest)

end Seeker.Fork240
