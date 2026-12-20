/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_the_unchanged_original_service_and_every_first_pair_support_the_exact_three_sign_classification
title: The original writer and full three-address task support the classification and every pair needed to test it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: The original writer and full three-address task support the classification and every pair needed to test it.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_both_first_pair_readings_support_a_nonconstant_common_test_but_only_one_retains_a_half_turn

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

theorem named236 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    (∀ a b, ∃ (v : Word Fr gTwo gTwo) (y : Room),
      paid C hr x (serveThenSettle89.append v) y ∧ y.1 = (afterService89 named83).1 ∧
        signAt y 0 = a ∧ signAt y 1 = b) ∧
    (∀ m T, allThree hr x (afterService89 named83) serveThenSettle89 m T ↔
      triangle (result m) T) ∧
    (∀ m, regroup (result m) unpack ↔
      ∃ T, allThree hr x (afterService89 named83) serveThenSettle89 m T ∧ sensitive T) ∧
    (∀ T, allThree hr x (afterService89 named83) serveThenSettle89 false T ↔
      ∃ f : Signs → Bool, ∀ a b c, T a b c = f (total a b c)) ∧
    (∀ T, allThree hr x (afterService89 named83) serveThenSettle89 true T ↔
      ∃ f : Bool → Bool, ∀ a b c, T a b c = f (evenTest a b c)) ∧
    (∀ m, allThree hr x (afterService89 named83) serveThenSettle89 m evenTest) ∧
    (∃ T, available hr x (afterService89 named83) serveThenSettle89 true T ∧
      available hr x (afterService89 named83) serveThenSettle89 true (bc T) ∧
      sensitive T ∧ ¬ available hr x (afterService89 named83) serveThenSettle89 true (ac T)) ∧
    let b := spin origin
    ∃ (v r u : Word Fr gTwo gTwo) (y z h : Room),
      paid C hr x (serveThenSettle89.append v) y ∧ signAt y 0 = origin ∧ signAt y 1 = origin ∧
      paid C hr x (serveThenSettle89.append r) z ∧ signAt z 0 = b ∧ signAt z 1 = b ∧
      (∀ m, paid C hr x ((serveThenSettle89.append v).append (recorder m)) (finish m y) ∧
        paid C hr x ((serveThenSettle89.append r).append (recorder m)) (finish m z)) ∧
      (∀ (k : Ctx) (a : Word Fr gTwo k),
        InClass C gTwo x ⟨k,((serveThenSettle89.append v).append (recorder true)).append a⟩ ↔
        InClass C gTwo x ⟨k,((serveThenSettle89.append r).append (recorder true)).append a⟩) ∧
      paid C hr x (((serveThenSettle89.append r).append (recorder false)).append u) h ∧
      ¬ InClass C gTwo x ⟨gTwo,((serveThenSettle89.append v).append (recorder false)).append u⟩ ∧
      charge (((serveThenSettle89.append v).append (recorder false)).append u) = keys := by
  intro x
  obtain ⟨a,c,d,e,f,g,h,i,j,_,_,p⟩ := launch C hc hr b
  exact ⟨a,c,d,e,f,g,h,i,j,p,pairAfter p,triangleIff p,paidCriterion p,paidSum p,paidParity p,
    fun m => (sameParity p m).1,⟨_,leftRightNotEnough p⟩,control p⟩

end Seeker.Factor236
