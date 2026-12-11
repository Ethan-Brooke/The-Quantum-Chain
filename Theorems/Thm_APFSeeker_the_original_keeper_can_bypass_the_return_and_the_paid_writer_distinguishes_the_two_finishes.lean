/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_original_keeper_can_bypass_the_return_and_the_paid_writer_distinguishes_the_two_finishes
title: The original keeper is an admitted alternative that the home writer can distinguish
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: After the exact same instrumented prefix the original keeper can finish the full task in the same three keys. Appending the home writer separates this finish from the recovered predecessor on those keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_repeated_pair_returns_the_original_readings_on_the_only_executable_path_and_counts_all_three_keys

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Offer115

open APFPaper6.TwoWaysGrid (gainPair zeroJ onlyAtJ)
open APFPaper6.TwoWays (cmul)

theorem keeperAlternative (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) :
    let w := sameWord.val.2.append ((outward b).append (pKeepTwo site).val.2)
    let z := ServingMotion.finish (first b y)
    Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
    charge w = keys ∧ ∀ ε, bill86 ε w = 3*ε := by
  intro w z
  obtain ⟨_,_,paid,_⟩ := Seeker.Home100.servedShape run
  have h : (first b y).1.1 (pairKey site) = true := by cases b <;> exact paid
  have go : Executes step w x z :=
    (executes_append step _ _ _ _).2 ⟨_,run,(executes_append step _ _ _ _).2
      ⟨_,reachFirst b y,(ServingMotion.executes_iff site _ _).2 ⟨h,rfl⟩⟩⟩
  have tailKeys : charge (outward b) ⊆ keys := by
    have old := (costs b b (!b)).1
    change charge (Seeker.Coupling.trial.append ((outward b).append (back b (!b)))) = keys at old
    rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_left,charge_append] at old
    exact Finset.Subset.trans Finset.subset_union_left old
  have price : charge w = keys := by
    let keep : LocalWord := (pKeepTwo site).val.2
    change charge (Seeker.Coupling.trial.append ((outward b).append keep)) = keys
    rw [charge_append,charge_append,Seeker.Coupling.cost.2.1,
      show charge keep = keys from rfl,Finset.union_eq_right.2 tailKeys,Finset.union_idempotent]
  refine ⟨go,⟨⟨_,go⟩,?_⟩,FamilyRepair.established C hr site (first b y) h,price,priced97 _ price⟩
  change calibration gTwo (charge w) ≤ cap C gTwo
  rw [price]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem probePrice (p : LocalWord) (paid : charge p = keys) :
    charge (p.append (Word.single (writer site))) = keys := by
  have old : keptFrag gTwo gTwo gTwo (writer site) ∪ charge (pKeepTwo site).val.2 = keys :=
    bill_at_every_phase 0 site
  rw [charge_append,paid,Finset.union_eq_left]
  change keptFrag gTwo gTwo gTwo (writer site) ∪ ∅ ⊆ keys
  rw [Finset.union_empty,←old]
  exact Finset.subset_union_left

theorem probeAfter (C : NNReal) (hc : 1 ≤ C) (p : LocalWord) {x z : Room}
    (go : Executes step p x z) (paid : charge p = keys) :
    InClass C gTwo x ⟨gTwo,p.append (Word.single (writer site))⟩ ↔ runs (writer site) z := by
  rw [Seeker.Ring109.suffixAfterThreeKeys C p go paid]
  constructor
  · rintro ⟨⟨_,_,⟨h,_⟩,_⟩,_⟩
    exact h
  · intro h
    have price := probePrice p paid
    rw [charge_append,paid] at price
    exact ⟨⟨_,act (writer site) z,⟨h,rfl⟩,rfl⟩,price.symm ▸
      (show calibration gTwo keys ≤ cap C gTwo from
        (ServingMotion.admitted_from_start C hc site Finset.univ).2)⟩

theorem writerAtReturn {x y : Room} (run : Executes step sameWord.val.2 x y) (b : Bool) :
    runs (writer site) (returned b y) ↔ b = false := by
  change gainPair false ((returned b y).1.2 site site) ≠ zeroJ ↔ _
  rw [predecessor run b]
  cases b
  · obtain ⟨j,loc,_,live⟩ := Seeker.Home100.servedShape run
    change gainPair false (CornerScalar.joint zeroGain (y.1.2 site site)) ≠ zeroJ ↔ _
    rw [loc]
    refine iff_of_true ?_ rfl
    intro lost
    apply live
    apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
      simp [CornerScalar.joint,CornerScalar.num,zeroGain,gainPair,onlyAtJ,
        cmul,zeroJ,TurnRule3.Num4.mk.injEq] at lost ⊢ <;> omega
  · change gainPair false (CornerScalar.joint zeroGain ((move91 y).1.2 site site)) ≠ zeroJ ↔ _
    rw [oneDark run]
    exact iff_of_false (fun h => h rfl) (by decide)

/-- The two successful histories disagree on a further actual writer. Both formal
extended prices remain three, although only one extended history executes. -/
theorem differentNext (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) :
    let p := history b b (!b)
    let q : LocalWord := sameWord.val.2.append ((outward b).append (pKeepTwo site).val.2)
    let u := Word.single (writer site)
    (InClass C gTwo x ⟨gTwo,p.append u⟩ ↔ b = false) ∧
    (InClass C gTwo x ⟨gTwo,q.append u⟩ ↔ b = true) ∧
    charge (p.append u) = keys ∧ charge (q.append u) = keys ∧
    ∀ ε, bill86 ε (p.append u) = 3*ε ∧ bill86 ε (q.append u) = 3*ε := by
  intro p q u
  obtain ⟨go,_,_,pq,_⟩ := keeperAlternative C hc hr run b
  have pp := (costs b b (!b)).1
  have kp := probePrice p pp
  have kq := probePrice q pq
  refine ⟨(probeAfter C hc p (throughBoth run b) pp).trans (writerAtReturn run b),
    (probeAfter C hc q go pq).trans ?_,kp,kq,fun ε => ⟨priced97 _ kp ε,priced97 _ kq ε⟩⟩
  exact (firstOnly run b true).trans eq_comm

end Seeker.Offer115
