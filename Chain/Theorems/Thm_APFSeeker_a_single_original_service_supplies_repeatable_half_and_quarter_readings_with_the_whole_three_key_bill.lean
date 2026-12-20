/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_a_single_original_service_supplies_repeatable_half_and_quarter_readings_with_the_whole_three_key_bill
title: Both original launches carry the full task through two repeatable questions and their fixed three outcome reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: Both original launches carry the full task through two repeatable questions and their fixed three outcome reading. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_old_undisturbing_guards_can_have_no_single_effect_even_for_their_joint_support
import Theorems.Thm_APFSeeker_the_existing_occupant_fragment_contains_the_repeatable_sequence_and_reads_its_three_endings
import Theorems.Thm_APFSeeker_all_splits_fit_feasibility_but_only_one_agrees_with_the_actual_test_after_a_certain_first_outcome

set_option autoImplicit false

namespace Seeker.Serial315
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
      paid C hr x v s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      recovers C hr x v s ∧
      chance s (1-Q) = 1/2 ∧ chance s Q = 1/2 ∧
      Q * (1-D) * Q = (1/2 : ℝ) • Q ∧ Q * D * Q = (1/2 : ℝ) • Q ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        (chance (opposite t) (threeWay t a 1) =
          chance (landed t 3 (opposite t)) (screen (opposite s)) ↔ a = 1/2)) ∧
      ∃ (m : OccMs 2) (h : m.1 = 3),
        let E := fun i : Fin 3 => m.2.1 (Fin.cast h.symm i)
        let F := occupantFragment 2
        (∀ i, (E i).1 = threeWay t (1/2) i) ∧ E 1 = E 2 ∧
        F.weight (received s) (E 0) = 1/2 ∧
        F.weight (received s) (E 1) = 1/4 ∧
        F.weight (received s) (E 2) = 1/4 ∧
        ∀ (y z : Room) (u : Offer), paid C hr y u z →
          (∀ i, remaining C y u ⟨gTwo,refined s i⟩ ↔ 0 < F.weight (received z) (E i)) ∧
          F.weight (received z) (E 1) = F.weight (received z) (E 2) ∧
          F.weight (received z) (E 1) + F.weight (received z) (E 2) = chance z Q := by
  intro hr x
  obtain ⟨owner,mem,_,ad,run,write,carrier,keep,task,_,_,p⟩ := launch C hc hr b
  obtain ⟨extra,s,g,e,l,r⟩ := Seeker.Prediction312.prepare p
  have j := matrices hc g l r
  have half := (signature hc g l r).1
  refine ⟨owner,mem,ad,run,write,carrier,keep,task,p,extra,s,g,e,l,r,allFour hc g l r,
    ?_,half,j.1,j.2.1,?_,fragment hc g l r⟩
  · rw [← halved,map_sub,sizeOne,halved,half]
    norm_num
  · intro a lo hi
    exact (ambiguity hc g l r lo hi).2.2.2.2.2.2

end Seeker.Serial315
