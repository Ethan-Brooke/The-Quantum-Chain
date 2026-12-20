/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_same_original_trial_calibrates_the_unit_fragment_by_a_dark_reference_and_a_live_turn_at_three_keys
title: On one unchanged B06 launch the dark reference and a live turn supply the native support comparison for the odds criterion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: On one unchanged B06 launch the dark reference and a live turn supply the native support comparison for the odds criterion. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_rival_agrees_on_support_and_normalizes_every_binary_measurement_but_fails_at_three_equal_outcomes
import Theorems.Thm_APFSeeker_the_same_detector_is_dark_on_the_reference_and_live_on_the_next_prepared_turn

set_option autoImplicit false

namespace Seeker.Odds313
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

theorem trial (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (extra : Word Fr gTwo gTwo) (s : Room),
      let v := serveThenSettle89.append extra
      let t := after 0 s
      let k := v.append (nativeWord 0)
      let ask := detector (patternOf s)
      paid C hr x v s ∧ s.1 = (afterService89 named83).1 ∧ paid C hr x k t ∧
      chance s (screen s) = 0 ∧ chance t (screen s) = 1/2 ∧
      (¬ ∃ y, Executes step ask s y) ∧
      Persistence307.paid C hr x (k.append ask) (detected (patternOf s) t) ∧
      small (chance t) ∧ ¬ possible C x v (chance t) ∧
      (∀ r, remaining C x v ⟨gTwo,detector (patternOf r)⟩ ↔ 0 < chance s (screen r)) ∧
      (∀ W, small W → (possible C x v W ↔
        ∀ e : OccEf 2, W e.1 = (occupantFragment 2).weight (received s) e)) ∧
      (∀ W, small W → (possible C x k W ↔
        ∀ e : OccEf 2, W e.1 = (occupantFragment 2).weight (received t) e)) ∧
      possible C x v (rival s) ∧ ¬ small (rival s) := by
  intro hr x
  obtain ⟨owner,mem,_,ad,run,write,carrier,keep,task,_,_,p⟩ := launch C hc hr b
  obtain ⟨extra,s,q,g,l,r⟩ := prepare p
  obtain ⟨a,dark,half,no,full,ok,wrong⟩ := twoCuts hc q l r
  refine ⟨owner,mem,ad,run,write,carrier,keep,task,p,extra,s,q,g,a,dark,half,no,full,
    ok,wrong,native hc q,fun _ h => calibrated hc q h,fun _ h => calibrated hc a h,
    (sameSupport hc q).1,?_⟩
  intro h
  obtain ⟨m,k,_,_,sum⟩ := three s
  have e := (h m (le_of_eq k)).2
  linarith

end Seeker.Odds313
