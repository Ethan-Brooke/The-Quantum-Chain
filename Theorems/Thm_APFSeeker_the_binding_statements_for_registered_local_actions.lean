/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_binding_statements_for_registered_local_actions
title: Binding in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Binding146.lean and its original source and build records.
statement: Establishes binding results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheBindingForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper6.TwoWaysGrid (pairF)

open Seeker.Dispatch (Room)

open Seeker.Split146 (whereAt endpoint)

open Seeker.SourceCut146 (acquire response point up down negDown)

open Seeker.Address146 (move)

namespace Seeker.Binding146

theorem localMatch (p q : V3) (a offered : Bool) :
    (∃ z, Executes step (move q offered) (response a p true (occTwo p)) z) ↔
      q = p ∧ offered = a := by
  constructor
  · rintro ⟨z,ran⟩
    obtain ⟨h,k,_⟩ := (Address146.guard ..).mp ran
    exact (SourceCut146.ownGuards p q a offered).mp ⟨h,k⟩
  · intro h
    obtain ⟨bit,home⟩ := (SourceCut146.ownGuards p q a offered).mpr h
    exact ⟨_,(Address146.guard ..).mpr ⟨bit,home,rfl⟩⟩

theorem localBill (p : V3) (a : Bool) :
    charge (control p a) = charge (move p a) ∧ calibration gTwo (charge (control p a)) = 4 := by
  have subset : charge (acquire a p true) ⊆ charge (move p a) := by
    rw [SourceCut146.price,Address146.cost]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  have eq : charge (control p a) = charge (move p a) := by
    rw [control,charge_append,Finset.union_eq_right.mpr subset]
  refine ⟨eq,?_⟩
  have fresh : Address146.key p a ∉ resource gTwo (pKeepTwo p).val := by
    rw [ServingMotion.original_records]
    simp [Address146.key,Address146.wayKey,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]
  have three := ServingMotion.exact_bill p
  change (((resource gTwo (pKeepTwo p).val).card : Nat) : NNReal) = 3 at three
  rw [eq,Address146.cost]
  change (((_ : Finset (Rec gTwo)).card : Nat) : NNReal) = 4
  rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,three]
  norm_num

theorem localTrial (C : NNReal) (hr : Respects C) (p : V3) (a : Bool) :
    let x := occTwo p
    let y := response a p true x
    let z := HomeMove146.out a y
    let w := control p a
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    Address146.prot p a ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step w x z ∧ (∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C z) = true) ∧
    (∀ ε, Price086.bill86 ε w = 4*ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (charge w ∪ charge u) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨member,prepare,_,all,_,bit,home,_,_,_⟩ := SourceCut146.actualOwnerWay C hr p a
  have ran : Executes step w x z := (executes_append step _ _ _ _).2
    ⟨y,prepare,(Address146.guard ..).2 ⟨bit,home,rfl⟩⟩
  have size := (localBill p a).2
  refine ⟨member,Address146.full C hr p a,ran,?_,?_,?_,fun u => Close124.fitsAfter C w ran u⟩
  · intro t ht
    have h := all t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    change d.val z = true
    change d.val y = true at h
    rcases Finset.mem_insert.mp hd with eq | inside
    · subst d
      cases a <;> exact h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
      exact ServingMotion.finish_side _ _
  · intro ε
    change ε * calibration gTwo (charge (control p a)) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge (control p a)) ≤ _) ↔ _
    rw [size,and_iff_right ⟨_,ran⟩]

theorem directions (m : Seeker.Contact.Memory) :
    (response true site true (occTwo site)).1.2 = pairF (point site up) (point site down) ∧
    (response false TwoHomes145.remote true (occTwo TwoHomes145.remote)).1.2 =
      pairF (point TwoHomes145.remote negDown) (point TwoHomes145.remote up) ∧
    (endpoint m).1.2 = pairF (fun p => amplify (point site up p)) (point TwoHomes145.remote up) := by
  refine ⟨SourceCut146.ownField site true,SourceCut146.ownField _ false,?_⟩
  rw [Split146.product]
  have left : Split146.leftPacket = fun p => amplify (point site up p) := by
    funext p
    by_cases h : p = site <;> simp [Split146.leftPacket,point,h,up,amplify]
  rw [left]
  rfl

theorem matching (m : Seeker.Contact.Memory) (as : List Bool) (a offered : Bool) (p : V3) :
    ((∃ z, Executes step (move p offered) (response a (whereAt a) true (occTwo (whereAt a))) z) ↔
      p = whereAt a ∧ offered = a) ∧
    ((∃ z, Executes step (move p a) (Intertwine146.finish as (endpoint m)) z) ↔ p = whereAt a) :=
  ⟨localMatch ..,Intertwine146.choose ..⟩

end Seeker.Binding146
