/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_service_statements_for_service_at_two_homes
title: Service in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Service145.lean and its original source and build records.
statement: Establishes service results for service at two homes, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheServiceForServiceAtTwoHomes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Return (cls)

namespace Seeker.TwoHomes145

theorem makes (m : Seeker.Contact.Memory) :
    step gTwo gTwo (writer remote) (arrived (flatFinish m)) (written m) :=
  ⟨guard m,rfl⟩

theorem keptAtBoth (m : Seeker.Contact.Memory) :
    (arrived (flatFinish m)).1.1 (pairKey remote) = false ∧
    (closed m).1.1 (pairKey site) = true ∧ (closed m).1.1 (pairKey remote) = true := by
  refine ⟨rfl,?_,?_⟩
  · change Function.update (arrived (flatFinish m)).1.1 (pairKey remote) true (pairKey site) = true
    rw [Function.update_of_ne (by decide : pairKey site ≠ pairKey remote)]
    rfl
  · change Function.update (arrived (flatFinish m)).1.1 (pairKey remote) true (pairKey remote) = true
    exact Function.update_self ..

theorem endTasks (C : NNReal) (hr : Respects C) (m : Seeker.Contact.Memory)
    (p : V3) (hp : p = site ∨ p = remote) :
    ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C (closed m)) = true := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (closed m) = true
  rcases Finset.mem_insert.mp hd with e | h
  · subst d
    rcases hp with rfl | rfl
    · exact (keptAtBoth m).2.1
    · exact (keptAtBoth m).2.2
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ServingMotion.finish_side _ _

theorem runRemote (m : Seeker.Contact.Memory) :
    Executes step (writeServe remote) (arrived (flatFinish m)) (closed m) := by
  refine ⟨_,makes m,(ServingMotion.executes_iff remote _ _).2 ⟨?_,rfl⟩⟩
  exact (keptAtBoth m).2.2

theorem distinctAddress : extra ∉ keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide

theorem wholeKeys : charge history = insert extra keys := by
  rw [history,charge_append,charge_append,freeFlight,Finset.union_empty]
  have remoteCharge : charge (writeServe remote) = resource gTwo (pKeepTwo remote).val :=
    bill_at_every_phase 0 remote
  rw [Coupling.cost.2.1,remoteCharge]
  change resource gTwo (pKeepTwo site).val ∪ resource gTwo (pKeepTwo remote).val =
    insert extra (resource gTwo (pKeepTwo site).val)
  rw [ServingMotion.original_records,ServingMotion.original_records]
  ext r
  simp only [Finset.mem_union,Finset.map_singleton,Finset.mem_singleton,Finset.mem_insert]
  change ((_ ∨ _) ∨ r = extra ∨ _) ↔ _
  tauto

theorem size : calibration gTwo (insert extra keys) = 4 := by
  have three := Coupling.cost.2.2
  rw [Coupling.cost.2.1] at three
  change ((keys.card : Nat) : NNReal) = 3 at three
  change (((insert extra keys).card : Nat) : NNReal) = 4
  rw [Finset.card_insert_of_notMem distinctAddress,Nat.cast_add,three]
  norm_num

theorem twoHomes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site b m
    let z := closed m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step sameWord.val.2 x (flatFinish m) ∧ InClass C gTwo x sameWord.val ∧
    Seeker.Return.satisfies C hr (flatFinish m) ∧
    (∃ w : Pr gTwo, w.val = ⟨gTwo,writeServe remote⟩ ∧
      w ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    Executes step history x z ∧
    (∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C z) = true) ∧
    charge history = insert extra keys ∧ (∀ ε, Price086.bill86 ε history = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,history⟩ ↔ 4 ≤ cap C gTwo) ∧
    (4 ≤ cap C gTwo → (alignTwo C hr site).carrier ≠ (alignTwo C hr remote).carrier) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,history.append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (insert extra keys ∪ charge u) ≤ cap C gTwo) := by
  intro x z
  obtain ⟨ran,ad,_,_,_,met,_⟩ := Derivation.originalRun C hc hr b m
  have total : Executes step history x z :=
    (executes_append step _ _ _ _).2
      ⟨_,(executes_append step _ _ _ _).2 ⟨_,ran,flies _⟩,runRemote m⟩
  refine ⟨Set.mem_singleton _,Set.mem_singleton _,(Derivation.exactTask C hr).1,ran,ad,met,
    Anchored130.writerProtocol C hr remote,total,endTasks C hr m,wholeKeys,?_,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge history) = _
    rw [wholeKeys,size,mul_comm]
  · change ((∃ t, Executes step history x t) ∧ calibration gTwo (charge history) ≤ _) ↔ _
    rw [wholeKeys,size,and_iff_right ⟨_,total⟩]
  · intro cap4 same
    exact (by decide : site ≠ remote)
      ((OriginalOwner130.carrierHome C hr (le_trans (by norm_num : (1 : NNReal) ≤ 4) cap4) site remote).mp same)
  · intro j u
    simpa only [wholeKeys] using Close124.fitsAfter C history total u

end Seeker.TwoHomes145
