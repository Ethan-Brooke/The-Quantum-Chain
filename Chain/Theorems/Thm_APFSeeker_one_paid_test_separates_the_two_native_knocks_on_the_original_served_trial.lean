/-
APF Foundation Ledger — private research, Seeker 222
name: APFSeeker_one_paid_test_separates_the_two_native_knocks_on_the_original_served_trial
title: A single charged-history test separates the two held knocks at the unchanged original task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Knock132, Sib 546 and 548, original B06 marks.
statement: A single charged-history test separates the two held knocks at the unchanged original task. Two held factors of one room. No independent owner identification.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_held_outputs_realize_the_opposite_sheet_score_and_probe

set_option autoImplicit false

namespace Seeker.Sheet222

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

theorem taskWith (C : NNReal) (hr : Respects C) (s : Room) (m : Memory)
    (met : satisfies C hr s) (own : ∀ i : Fin 2, value (m.1 i) = true) :
    satisfies C hr (s.1,m) := by
  intro t ht
  have ok := met t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (s.1,m) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact ok
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inside
    change sideAt twoModulators.dims twoModulators.content i m = true
    simp only [sideAt, own i, Bool.true_or]

theorem extend (C : NNReal) (hr : Respects C) (k : Fin 2) (x z : Room)
    (complete : Executes step (wholeWord k) x z) (adm : InClass C gTwo x ⟨gTwo,wholeWord k⟩)
    (met : satisfies C hr z) (price : charge (wholeWord k) = keys) :
    charge (history k) = keys ∧ (∀ ε, bill86 ε (history k) = 3 * ε) ∧
    (InClass C gTwo x ⟨gTwo,history k⟩ ↔ 0 < scoreJM (joint z.2) ref) ∧
    (InClass C gTwo x ⟨gTwo,history k⟩ →
      Executes step (history k) x (seen z) ∧ satisfies C hr (seen z) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo x ⟨t,(history k).append u⟩ ↔
          (∃ v, Executes step u (seen z) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  have capOK := adm.2
  change calibration gTwo (charge (wholeWord k)) ≤ cap C gTwo at capOK
  rw [price] at capOK
  have paid : charge (history k) = keys := by
    rw [history,charge_append,price,Finset.union_eq_left.mpr scanCost]
  have bound : InClass C gTwo x ⟨gTwo,history k⟩ ↔ 0 < scoreJM (joint z.2) ref := by
    rw [history,Close124.fitsAfter C _ complete,scanIff,price,Finset.union_eq_left.mpr scanCost]
    exact and_iff_left capOK
  refine ⟨paid,?_,bound,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (history k)) = 3 * ε
    rw [paid,ServingMotion.exact_bill site,mul_comm]
  · intro a
    have yes (i : Fin 2) : value ((seen z).2.1 i) = true := (answer z.2 i).mpr (bound.mp a)
    have e : Executes step (history k) x (seen z) := by
      apply (executes_append step (wholeWord k) scan x (seen z)).mpr
      exact ⟨z,complete,seen z,⟨trivial,rfl⟩,seen z,⟨yes 0,rfl⟩,rfl⟩
    refine ⟨e,taskWith C hr z (seen z).2 met yes,?_⟩
    intro t u
    rw [Close124.fitsAfter C _ e,paid]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let s := afterService89 named83
    let z := after k s
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    Executes step serveThenSettle89 x s ∧ satisfies C hr s ∧ (∀ j, held (context89 s.2 j)) ∧
    Executes step (nativeWord k) s z ∧ z.1 = s.1 ∧ (∀ j, held (context89 z.2 j)) ∧
    toCN (numN (tallyN (family89 z.2))) k = Complex.I * toCN (numN (tallyN (family89 s.2))) k ∧
    toCN (numN (tallyN (family89 z.2))) k ≠ toCN (numN (tallyN (family89 s.2))) k ∧
    (∀ j : Fin 2, j ≠ k → toCN (numN (tallyN (family89 z.2))) j =
      toCN (numN (tallyN (family89 s.2))) j) ∧
    Executes step (wholeWord k) x z ∧ InClass C gTwo x ⟨gTwo,wholeWord k⟩ ∧ satisfies C hr z ∧
    charge (nativeWord k) = {inrE gTwo k} ∧ charge (wholeWord k) = keys ∧
    (∀ ε : NNReal, bill86 ε (wholeWord k) = 3 * ε) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(wholeWord k).append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
    charge (history k) = keys ∧ (∀ ε, bill86 ε (history k) = 3 * ε) ∧
    (InClass C gTwo x ⟨gTwo,history k⟩ ↔ 0 < scoreJM (joint z.2) ref) ∧
    (InClass C gTwo x ⟨gTwo,history k⟩ →
      Executes step (history k) x (seen z) ∧ satisfies C hr (seen z) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo x ⟨t,(history k).append u⟩ ↔
          (∃ v, Executes step u (seen z) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro x s z
  obtain ⟨owner,mem,word,ad,serve,write,carrier,keep,full,sweep,free,settled,task,h,run,
    grid,hz,turn,changeNum,other,complete,adm,met,singleton,price,bill,future⟩ :=
    Knock132.named C hc hr b k
  have e := extend C hr k x z complete adm met price
  exact ⟨owner,mem,word,ad,serve,write,carrier,keep,full,sweep,free,settled,task,h,run,
    grid,hz,turn,changeNum,other,complete,adm,met,singleton,price,bill,@future,e⟩

theorem separates (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    joint (after 0 s).2 = knockFirst (joint s.2) ∧
    joint (after 1 s).2 = knockSecond (joint s.2) ∧
    productReading (joint (after 0 s).2) = productReading (joint (after 1 s).2) ∧
    (InClass C gTwo x ⟨gTwo,history 0⟩ ↔ ¬ InClass C gTwo x ⟨gTwo,history 1⟩) := by
  intro x s
  have atK (k : Fin 2) :
      (∀ j, held (context89 s.2 j)) ∧
        (InClass C gTwo x ⟨gTwo,history k⟩ ↔ 0 < scoreJM (joint (after k s).2) ref) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,answer,_⟩ :=
      named C hc hr b k
    exact ⟨h,answer⟩
  have h := (atK 0).1
  obtain ⟨u,v⟩ := pairAction s.2 h
  obtain ⟨eq,opp⟩ := split s.2 h
  refine ⟨u,v,eq,?_⟩
  rw [(atK 0).2,(atK 1).2]
  exact opp

end Seeker.Sheet222
