/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_two_tagged_receiver_copies_execute_each_original_service_and_pay_their_whole_histories
title: The two original serving operations commute on separate receiver copies and pay for both complete histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the parked two-owner interleaving and the named four-address original receiver trial.
status: Two independently prepared copies of the supplied original B06 world and the same served alignment on each. The model's single composite field requires its own source identification.
statement: Either order of the actual serving operations gives the identical pair of complete rooms. Each action changes its own pair record and preserves the other complete room. Each owner retains the full task, prefix admission and its own spent-address union for future words. Owner-tagged service keys number six, and complete prepared histories cost eight epsilon.
-/
import Definitions.Def_APFSeeker_TheOwnerPairOfOriginalReceiverWordsAndTheirSeparateLedgers
import Theorems.Thm_APFSeeker_the_original_serving_word_keeps_the_same_input_K4_corner_at_weight_one_hundred_twenty_eight_for_four_addresses

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies)
open Seeker.Match128

namespace Seeker.OwnerPair130

theorem admittedSide (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := prepared b named83
    let z := finished b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step preword x y ∧ Executes step sameWord.val.2 y z ∧ InClass C gTwo y sameWord.val ∧
    satisfies C hr z ∧ Executes step word x z ∧
    (InClass C gTwo x ⟨gTwo,word⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,word.append u⟩ ↔
      (∃ s, Executes step u z s) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨owner,joint,p,w,ad,_,task,whole,_,_,_,fit,future⟩ :=
    Run128.served C hc hr b named83 (firstOpen128 b named83) (pairOpen128 b named83)
  exact ⟨owner,joint,p,w,ad,task,whole,fit,future⟩

theorem changesBook (b : Bool) :
    (prepared b named83).1.1 (pairKey site) = false ∧
    (finished b named83).1.1 (pairKey site) = true := by
  have diff : entry ≠ pairKey site := by intro eq; cases eq
  change Function.update (fun _ => false) entry true (pairKey site) = false ∧
    (Function.update (Function.update (fun _ => false) entry true) (pairKey site) true) (pairKey site) = true
  simp [Function.update_of_ne,Ne.symm diff]

theorem bothOrders (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a b : Bool) :
    let p := prepared a named83
    let q := prepared b named83
    let r := finished a named83
    let s := finished b named83
    left sameWord.val.2 (p,q) (r,q) ∧ right sameWord.val.2 (r,q) (r,s) ∧
    right sameWord.val.2 (p,q) (p,s) ∧ left sameWord.val.2 (p,s) (r,s) ∧
    satisfies C hr r ∧ satisfies C hr s := by
  obtain ⟨_,_,_,ha,_,ta,_⟩ := admittedSide C hc hr a
  obtain ⟨_,_,_,hb,_,tb,_⟩ := admittedSide C hc hr b
  exact ⟨⟨ha,rfl⟩,⟨hb,rfl⟩,⟨hb,rfl⟩,⟨ha,rfl⟩,ta,tb⟩

theorem preparedTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a b : Bool) :
    let x := FirstPairRecord.start site a named83
    let y := FirstPairRecord.start site b named83
    let p := prepared a named83
    let q := prepared b named83
    let r := finished a named83
    let s := finished b named83
    left preword (x,y) (p,y) ∧ right preword (p,y) (p,q) ∧
    left sameWord.val.2 (p,q) (r,q) ∧ right sameWord.val.2 (r,q) (r,s) ∧
    satisfies C hr r ∧ satisfies C hr s ∧
    ((InClass C gTwo x ⟨gTwo,word⟩ ∧ InClass C gTwo y ⟨gTwo,word⟩) ↔
       4 ≤ cap C gTwo) := by
  obtain ⟨_,_,pa,wa,_,ta,_,fa,_⟩ := admittedSide C hc hr a
  obtain ⟨_,_,pb,wb,_,tb,_,fb,_⟩ := admittedSide C hc hr b
  exact ⟨⟨pa,rfl⟩,⟨pb,rfl⟩,⟨wa,rfl⟩,⟨wb,rfl⟩,ta,tb,
    ⟨fun h => fa.mp h.1,fun h => ⟨fa.mpr h,fb.mpr h⟩⟩⟩

theorem totalBill (ε : NNReal) :
    (tagged sameWord.val.2 sameWord.val.2).card = 6 ∧
    tagged word word = (insert key keys).disjSum (insert key keys) ∧
    ε * ((tagged word word).card : NNReal) = 8 * ε := by
  have service : (charge sameWord.val.2).card = 3 := by
    have original := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at original
    rw [show charge sameWord.val.2 = keys from Coupling.cost.2.1]
    exact_mod_cast original
  have whole : (charge word).card = 4 := by
    have size := Run128.sizeAll
    change ((charge word).card : NNReal) = 4 at size
    exact_mod_cast size
  refine ⟨by simp [tagged,Finset.card_disjSum,service],by simp [tagged, Run128.chargeAll],?_⟩
  simp [tagged,Finset.card_disjSum,whole,mul_comm]

theorem futureLedgers {g h : Ctx} (u : Word Fr gTwo g) (v : Word Fr gTwo h) :
    tagged (word.append u) (word.append v) =
      (insert key keys ∪ charge u).disjSum (insert key keys ∪ charge v) := by
  simp only [tagged,charge_append,Run128.chargeAll]

end Seeker.OwnerPair130
