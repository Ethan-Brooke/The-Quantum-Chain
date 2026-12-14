/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_bill_statements_for_link_geometry_and_receiver_execution
title: Bill in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Bill142.lean and its original source and build records.
statement: The common experiment starts before the unchanged B06 service. On every input the pickup executes; the final successful native make and reread require the fifth key.
-/
import Theorems.Thm_APFSeeker_the_planar_core_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.PlanarTrial142

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flight flightRun flightCharge carried physicalField served uniqueEnd)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup detector)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

private theorem joinRun {g h j : Ctx} (p : Word Fr g h) (q : Word Fr h j)
    {x : StQ g} {y : StQ h} {z : StQ j}
    (first : Executes stepQO p x y) (second : Executes stepQO q y z) :
    Executes stepQO (p.append q) x z :=
  (executes_append stepQO p q x z).mpr ⟨y,first,second⟩

private theorem joinIff {g h j : Ctx} (p : Word Fr g h) (q : Word Fr h j)
    {x : StQ g} {y : StQ h} (z : StQ j) (active : Prop)
    (first : Executes stepQO p x y)
    (second : ∀ t, Executes stepQO q y t ↔ active ∧ t = z) (t : StQ j) :
    Executes stepQO (p.append q) x t ↔ active ∧ t = z := by
  rw [executes_append]
  constructor
  · rintro ⟨m,hm,ht⟩
    have e := uniqueEnd p hm first
    subst m
    exact (second _).mp ht
  · intro h
    exact ⟨_,first,(second _).mpr h⟩

private theorem spentOn (p : Word Fr gTwo gTwo) (old : charge p = keys) :
    charge (p.append throughPickup) = insert pickAddr keys ∧ charge (p.append scan) = paid := by
  rw [charge_append,charge_append,old,pickupCharge,scanCharge]
  constructor
  · rw [Finset.union_comm,Finset.singleton_union]
  · ext r
    simp [paid]

private theorem originalParts (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (service : HeldGrid138.OriginalRun C hr b k) :
    satisfies C hr (served k) ∧ charge (Knock132.wholeWord k) = keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,_,spent,_,_⟩ := service
  exact ⟨task,spent⟩

private theorem liftTask (C : NNReal) (hr : Respects C) (L : LinksQ) (s : St gTwo)
    (ht : satisfies C hr s) : satisfies C hr ((liftRoom L s).1.1,(liftRoom L s).2) := ht

private theorem keep (x : StQ gTwo) :
    (terminal x).1.1.1 pickKey = true ∧ (terminal x).1.1.1 catchKey = true := by
  rw [(finalLedger x).1]
  have dist : pickKey ≠ catchKey := by decide +kernel
  rw [Function.update_of_ne dist,Function.update_self,Function.update_self]
  exact ⟨rfl,rfl⟩

private theorem earlyClass (C : NNReal) (p : Word Fr gTwo (context 5)) {x : StQ gTwo}
    {z : StQ (context 5)} (run : Executes stepQO p x z)
    (spent : charge p = insert pickAddr keys) :
    InClassQO C gTwo x ⟨context 5,p⟩ ↔ 4 ≤ cap C gTwo := by
  change ((∃ t, Executes stepQO p x t) ∧ calibration gTwo (charge p) ≤ _) ↔ _
  rw [spent,cost.1]
  exact and_iff_right ⟨z,run⟩

private theorem priced (C : NNReal) (p : Word Fr gTwo gTwo) (x z : StQ gTwo) (active : Prop)
    (run : ∀ t, Executes stepQO p x t ↔ active ∧ t = z) (spent : charge p = paid) :
    (∀ ε : NNReal, Price086.bill86 ε p = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,p⟩ ↔ active ∧ 5 ≤ cap C gTwo) ∧
    (active → ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,p.append u⟩ ↔
      (∃ t, Executes stepQO u z t) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge p) = 5 * ε
    rw [spent,cost.2,mul_comm]
  · change ((∃ t, Executes stepQO p x t) ∧ calibration gTwo (charge p) ≤ _) ↔ _
    rw [spent,cost.2]
    constructor
    · rintro ⟨⟨t,h⟩,budget⟩
      exact ⟨((run t).mp h).1,budget⟩
    · rintro ⟨h,budget⟩
      exact ⟨⟨z,(run z).mpr ⟨h,rfl⟩⟩,budget⟩
  · intro h t u
    simpa only [spent] using Trial142.suffix C p ((run z).mpr ⟨h,rfl⟩) u

/-- The common experiment starts before the unchanged B06 service. On every input the
pickup executes; the final successful native make and reread require the fifth key. -/
theorem bundle (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (L : LinksQ) (active : Prop)
    (hMid : Executes stepQO throughPickup (liftRoom L (served k)) (mid (liftRoom L (served k))))
    (hScan : ∀ t, Executes stepQO scan (liftRoom L (served k)) t ↔
      active ∧ t = terminal (liftRoom L (served k))) :
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let serviceWord := Knock132.wholeWord k
    let early := serviceWord.append throughPickup
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO serviceWord x z ∧ InClassQO C gTwo x ⟨gTwo,serviceWord⟩ ∧
    Executes stepQO early x (mid z) ∧ charge early = insert pickAddr keys ∧
    (InClassQO C gTwo x ⟨context 5,early⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ t, Executes stepQO (full k) x t ↔ active ∧ t = terminal z) ∧
    charge (full k) = paid ∧ (∀ ε : NNReal, Price086.bill86 ε (full k) = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ active ∧ 5 ≤ cap C gTwo) ∧
    (active → satisfies C hr ((terminal z).1.1,(terminal z).2) ∧
      (terminal z).1.1.1 pickKey = true ∧ (terminal z).1.1.1 catchKey = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
        (∃ t, Executes stepQO u (terminal z) t) ∧
        calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) := by
  intro x z serviceWord early
  obtain ⟨service,allLinks⟩ := TrialField140.named C hc hr b k
  obtain ⟨before,ad,_⟩ := allLinks L
  obtain ⟨task,old⟩ := originalParts C hr b k service
  obtain ⟨four,five⟩ := spentOn serviceWord old
  have two := joinRun serviceWord throughPickup before hMid
  have whole := joinIff serviceWord scan (terminal z) active before hScan
  obtain ⟨bill,capacity,future⟩ := priced C (full k) x (terminal z) active whole five
  have keepAll := preservesTask C hr z (liftTask C hr L (served k) task)
  exact ⟨service,before,ad,two,four,earlyClass C early two four,whole,five,bill,capacity,
    fun a => ⟨keepAll,(keep z).1,(keep z).2,fun u => future a u⟩⟩

end Seeker.PlanarTrial142
