/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
title: The original service and the certain outcome retain the whole task and three keys for the calibrated later tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: The original service and the certain outcome retain the whole task and three keys for the calibrated later tests. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_consistent_assignment_for_the_actual_two_stage_trial_gives_two_equal_matrices
import Theorems.Thm_APFSeeker_one_costed_history_question_can_change_its_assigned_weight_without_any_change_in_which_words_execute

set_option autoImplicit false

namespace Seeker.Certain316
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

open Seeker.Odds313

open Seeker.Refine314

open Seeker.Serial315

theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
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

    ∃ (extra : Offer) (s : Room),
      let v := serveThenSettle89.append extra
      let t := after 0 s
      let Q := screen t
      let D := screen s
      let j := v.append (nativeWord 0)
      let c := opposite t
      let y0 := atControl t 3
      let u := controlWord j
      let q := controlEnd j t 3
      paid C hr x v s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      paid C hr x j t ∧ paid C hr x u c ∧ chance c Q = 1 ∧
      paid C hr x q y0 ∧ Executes step (stageWord t 3) c y0 ∧
      ¬ remaining C x j ⟨gTwo,stageWord t 3⟩ ∧
      ¬ remaining C x u ⟨gTwo,stageWord c 1⟩ ∧
      ¬ remaining C x q ⟨gTwo,ask y0⟩ ∧
      (∀ A, valid A → chance y0 A = chance c A) ∧
      (¬ remaining C x u ⟨gTwo,cellTest90 17⟩) ∧
      (∃ z, Persistence307.paid C hr x (q.append (cellTest90 17)) z) ∧
      remaining C x u ≠ remaining C x q ∧
      paid C hr x (q.append (leftNext s)) (landed (opposite s) 0 y0) ∧
      paid C hr x (q.append (rightNext s)) (landed s 2 y0) ∧
      checks C x j t 3 1 (pull t 3) ∧
      (∀ F, checks C x j t 3 1 F →
        (∀ A, valid A → chance c (F A) = chance y0 A) ∧
        F (1-D) = (1/2 : ℝ) • Q ∧ F D = F (1-D) ∧
        chance c (F D) = 1/2 ∧ chance c (F (1-D)) = 1/2 ∧
        chance s (1-Q) = 1/2 ∧ chance s (F D) = 1/4 ∧ chance s (F (1-D)) = 1/4) ∧
      chance y0 (1-D) = 1/2 ∧
      chance c (listed y0 s 2 (1-D) • Q) = 3/4 ∧
      chance c (listed y0 s 3 (1-D) • Q) = 1/2 := by
  intro hr x
  obtain ⟨owner,mem,_,ad,run,write,carrier,keep,task,_,_,p⟩ := launch C hc hr b
  obtain ⟨extra,s,g,e,l,r⟩ := Seeker.Prediction312.prepare p
  have j := turnPaid g 0
  obtain ⟨q,unit,a,b0,i,k,dark⟩ := controls hc j 3 1
  obtain ⟨_,_,_,scores,old,new0,diff⟩ := change hc g l r
  obtain ⟨_,_,c,d⟩ := identicalTests hc g l r
  obtain ⟨half,alt,regular,_⟩ := sharp hc g l r
  exact ⟨owner,mem,ad,run,write,carrier,keep,task,p,extra,s,g,e,l,r,j,q,unit,a,b0,i,k,dark,
    scores,old,new0,diff,c,d,existence j 3 1,fun _ h => quarters hc g l r h,half,alt,regular⟩

end Seeker.Certain316
