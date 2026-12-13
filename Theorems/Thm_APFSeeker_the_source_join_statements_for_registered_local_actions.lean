/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_source_join_statements_for_registered_local_actions
title: Source join in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceJoin146.lean and its original source and build records.
statement: Establishes source join results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSourceJoinForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper6.TwoWaysGrid (pairF JField)

open Seeker.Dispatch (Room)

open Seeker.Split146 (whereAt endpoint spent)

open Seeker.SourceCut146 (acquire response point up down negDown)

open Seeker.Address146 (move)

open Seeker.HomeMove146 (out)

open Seeker.TwoHomes145 (remote)

open Seeker.SourceMap146 (extractLeft extractRight scaled)

open Seeker.FieldLap130 (singleLap)

namespace Seeker.SourceJoin146

theorem localExecution (a : Bool) (ks : List Bool) (s : Room)
    (book : s.1.1 = (start a).1.1) :
    Executes step (localSteps a ks) s (solo a ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    by_cases e : k = a
    · simp only [localSteps,solo,if_pos e]
      obtain ⟨w,h⟩ := (SourceCut146.ownGuards (whereAt a) (whereAt a) a a).2 ⟨rfl,rfl⟩
      exact (executes_append step _ _ _ _).2 ⟨_,
        (Address146.guard ..).2 ⟨book ▸ w,book ▸ h,rfl⟩,ih _ ((Address146.books a s).trans book)⟩
    · simpa only [localSteps,solo,if_neg e] using ih s book

private theorem covered (a : Bool) (ks : List Bool) :
    charge (localSteps a ks) ⊆ charge (move (whereAt a) a) := by
  induction ks with
  | nil => exact Finset.empty_subset _
  | cons k ks ih =>
    by_cases e : k = a
    · simp only [localSteps,if_pos e,charge_append]
      exact Finset.union_subset (fun _ h => h) ih
    · simpa only [localSteps,if_neg e] using ih

theorem individualRun (a : Bool) (ks : List Bool) :
    Executes step (individual a ks) (occTwo (whereAt a)) (solo a ks (start a)) ∧
      charge (individual a ks) ⊆ charge (Binding146.control (whereAt a) a) := by
  constructor
  · exact (executes_append step _ _ _ _).2 ⟨_,(SourceCut146.ownRunIff ..).2 ⟨rfl,rfl⟩,
      localExecution a ks _ rfl⟩
  · rw [individual,charge_append,(Binding146.localBill ..).1]
    apply Finset.union_subset _ (covered a ks)
    rw [SourceCut146.price,Address146.cost]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)

theorem individualAdmission (C : NNReal) (a : Bool) (ks : List Bool) (fits : 4 ≤ cap C gTwo) :
    InClass C gTwo (occTwo (whereAt a)) ⟨gTwo,individual a ks⟩ := by
  obtain ⟨ran,sub⟩ := individualRun a ks
  refine ⟨⟨_,ran⟩,le_trans ?_ fits⟩
  rw [← (Binding146.localBill (whereAt a) a).2]
  change (((charge (individual a ks)).card : Nat) : NNReal) ≤
    (((charge (Binding146.control (whereAt a) a)).card : Nat) : NNReal)
  exact_mod_cast Finset.card_le_card sub

theorem transport (ks : List Bool) (s l r : Room) (u v : V3 → Num4)
    (hl : l.1.2 = pairF u (point site down)) (hr : r.1.2 = pairF (point remote negDown) v)
    (hs : s.1.2 = pairF (scaled u) v) :
    (Intertwine146.finish ks s).1.2 = composite (solo true ks l) (solo false ks r) := by
  induction ks generalizing s l r u v with
  | nil => simpa only [Intertwine146.finish,solo,composite,hl,hr,SourceMap146.left,SourceMap146.right] using hs
  | cons k ks ih =>
    cases k
    · simpa only [Intertwine146.finish,solo,Bool.false_eq_true,if_false,if_true] using
        ih (out false s) l (out false r) u (singleLap v) hl
          (HomeMove146.onProduct _ _ _ hr).2 (HomeMove146.onProduct _ _ _ hs).2
    · have next := (HomeMove146.onProduct _ _ _ hs).1
      rw [SourceMap146.lap] at next
      simpa only [Intertwine146.finish,solo,Bool.true_eq_false,if_false,if_true] using
        ih (out true s) (out true l) r (singleLap u) v (HomeMove146.onProduct _ _ _ hl).1 hr next

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b first : Bool)
    (m : Seeker.Contact.Memory) (ks : List Bool) :
    let x := FirstPairRecord.start site b m
    let w := Intertwine146.history first ks
    let z := Intertwine146.finish ks (endpoint m)
    (∀ a, ⟨gTwo,alignTwo C hr (whereAt a)⟩ ∈ actualJointTwo C hr (whereAt a)) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 x (Derivation.flatFinish m) ∧ InClass C gTwo x Derivation.sameWord.val ∧
    (∀ a, Address146.prot (whereAt a) a ∈ Retarget.joints C hr gTwo (alignTwo C hr (whereAt a)).carried) ∧
    (∀ a, Executes step (individual a ks) (occTwo (whereAt a)) (solo a ks (start a))) ∧
    Executes step w x z ∧ z.1.2 = composite (solo true ks (start true)) (solo false ks (start false)) ∧
    (∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C z) = true) ∧
    charge w = spent ∧ (∀ ε, Price086.bill86 ε w = 6*ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) := by
  intro x w z
  obtain ⟨p,q,id,service,ad,prot,ran,task,_,paid,bill,can,future⟩ := Intertwine146.named C hc hr b first m ks
  obtain ⟨left,right,pair⟩ := Binding146.directions m
  exact ⟨fun a => by cases a <;> assumption,id,service,ad,prot,fun a => (individualRun a ks).1,
    ran,transport ks _ _ _ _ _ left right pair,task,paid,bill,can,future⟩

end Seeker.SourceJoin146
