/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_the_original_trial_has_one_protected_question_and_two_distinct_swappable_endings_at_three_keys
title: The original served trial supports every strict fraction for the same offers while the exchange singles out the symmetric division
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: The original served trial supports every strict fraction for the same offers while the exchange singles out the symmetric division. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_normalized_binary_lists_cannot_use_just_the_post_test_paid_profile_even_at_a_fixed_launch
import Theorems.Thm_APFSeeker_one_real_exchange_fixes_the_untouched_outcome_and_reverses_the_two_distinct_tags
import Theorems.Thm_APFSeeker_exactly_three_event_identifications_fix_the_two_half_weights_and_the_two_quarter_weights

set_option autoImplicit false

namespace Seeker.Refine314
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

open Seeker.Frame194 (exchangeWord exchangeRoom)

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
    ∃ (extra : Word Fr gTwo gTwo) (s : Room),
      let v := serveThenSettle89.append extra
      let t := after 0 s
      let k := fun i => v.append (tag t i)
      let m := v.append (ask (opposite t))
      let q := v.append (ask t)
      let z := result t s
      paid C hr x v s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      paid C hr x (v.append (nativeWord 0)) t ∧
      paid C hr x ((v.append (nativeWord 0)).append (nativeWord 0)) (after 0 t) ∧
      paid C hr x (((v.append (nativeWord 0)).append (nativeWord 0)).append (nativeWord 0))
        (opposite t) ∧
      chance s (screen t) = 1/2 ∧
      paid C hr x m (result (opposite t) s) ∧ paid C hr x q z ∧
      remaining C x m = remaining C x v ∧ remaining C x q = remaining C x v ∧
      (∀ i, paid C hr x (k i) (after i z)) ∧
      remaining C x (k 0) ≠ remaining C x (k 1) ∧
      paid C hr x (v.append exchangeWord) (exchangeRoom s) ∧
      remaining C x (v.append exchangeWord) = remaining C x v ∧
      remaining C x (m.append exchangeWord) = remaining C x m ∧
      remaining C x ((k 0).append exchangeWord) = remaining C x (k 1) ∧
      remaining C x ((k 1).append exchangeWord) = remaining C x (k 0) ∧
      coarse t 0 = fine t 0 ∧
      (∀ a : ℝ, 0 < a → a < 1 → supported C x v s (coarse t) (two t) ∧
        supported C x v s (fine t) (threeWay t a)) ∧
      (∀ a : ℝ, chance s (threeWay t a 1) = chance s (threeWay t a 2) ↔ a = 1/2) ∧
      chance s (threeWay t (1/2) 0) = 1/2 ∧
      chance s (threeWay t (1/2) 1) = 1/4 ∧ chance s (threeWay t (1/2) 2) = 1/4 ∧
      (¬ ∃ u : Offer, Executes step u z (after 0 z) ∧ Executes step u z (after 1 z)) := by
  intro hr x
  obtain ⟨owner,mem,_,ad,run,write,carrier,keep,task,_,_,p⟩ := launch C hc hr b
  obtain ⟨extra,s,g,e,l,r⟩ := prepare p
  obtain ⟨half,_,_,ends,diff,_⟩ := signature hc g l r
  obtain ⟨pa,pb,ea,eb,ex,ex0,_,ex1,_,ex2,ex3,no⟩ := onOffers hc g l r
  have h := turnPaid g 0
  obtain ⟨_,a,b',c,_⟩ := balanced s _ half 0
  refine ⟨owner,mem,ad,run,write,carrier,keep,task,p,extra,s,g,e,l,r,h,turnPaid h 0,
    turnPaid (turnPaid h 0) 0,half,pa,pb,ea,eb,ends,diff,ex,ex0,ex1,ex2,ex3,rfl,?_,
    fun t => (balanced s _ half t).1,a,b',c,no⟩
  intro a lo hi
  have f := splitSupport hc g h lo hi
  exact ⟨f.1,f.2.1⟩

end Seeker.Refine314
