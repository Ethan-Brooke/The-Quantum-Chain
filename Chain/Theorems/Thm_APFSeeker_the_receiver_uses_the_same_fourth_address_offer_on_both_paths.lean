/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_receiver_uses_the_same_fourth_address_offer_on_both_paths
title: The same listed book reading selects two executed response words on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, the original listed grid and finite policy in the compact 097 certificate, and the fourth-address original trial.
status: On the named supplied original world and the specified two-branch policy.
statement: One policy inspects the listed fourth address and returns a native response word. The made entry gives one crossing, the blank entry two, on reached rooms with equal input memory. The prefix and exact bill are kept.
note: The supplied decision tree is not one primitive fragment or a required scheduler. Its look has no separate charging rule; the common reservation includes the looked-at address. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fourth_address_gates_a_change_on_the_original_receiver
import Definitions.Def_APFSeeker_TheTwoNativeResponsesSelectedByTheFourthAddress

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FieldContinuation (Tree answer)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Record119 (read bit)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Radius102 (test probeKey)
open Seeker.Action123 (move moveRun moveCost nextValue keepsTask guarded gated)
open LawsOfForm (value)

namespace Seeker.Policy123

theorem readsSlot (q : V3) (s : Room) : SignInputs.listed s (slot q) = bit q s := rfl

theorem choice (q : V3) (s : Room) :
    answer (offer q) s = if bit q s then guarded q else twice := by
  simp only [offer,answer,readsSlot]
  split <;> simp_all

private theorem runTwice (s : Room) : Executes step twice s (Action123.next (Action123.next s)) :=
  (executes_append step _ _ _ _).mpr ⟨_,moveRun s,moveRun _⟩

private theorem costTwice : charge twice ⊆ keys := by
  change charge (move.append move) ⊆ keys
  rw [charge_append,Finset.union_idempotent]
  exact moveCost

/-- The factored charge includes an explicit reservation for the single address inspected by 'look'. -/
theorem namedPolicy (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    let pre : Word Fr gTwo gTwo := prefixWord b .onward
    let s := finish b .onward y
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ ∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
    ∃ (q : V3) (z : Room),
      let k := probeKey .first q
      let make : Word Fr gTwo gTwo := test .first q
      let setPrefix := pre.append make
      let blankPath := pre.append (answer (offer q) s)
      let setPath := setPrefix.append (answer (offer q) z)
      k ∉ keys ∧ bit q s = false ∧ bit q z = true ∧
      Executes step setPrefix x z ∧ z.2 = s.2 ∧
      answer (offer q) s = twice ∧ answer (offer q) z = guarded q ∧
      Executes step blankPath x (Action123.next (Action123.next s)) ∧
      Executes step setPath x (Action123.next z) ∧
      value ((Action123.next (Action123.next s)).2.2 2) = value (s.2.2 2) ∧
      value ((Action123.next z).2.2 2) = !(value (s.2.2 2)) ∧
      satisfies C hr (Action123.next (Action123.next s)) ∧ satisfies C hr (Action123.next z) ∧
      charge blankPath = keys ∧ charge setPath = insert k keys ∧
      (insert k (charge blankPath) = charge setPath) ∧ calibration gTwo (insert k (charge blankPath)) = 4 ∧
      (∀ ε, bill86 ε blankPath = 3*ε ∧ bill86 ε setPath = 4*ε) ∧
      InClass C gTwo x ⟨gTwo,blankPath⟩ ∧ (InClass C gTwo x ⟨gTwo,setPath⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∃ d e : Room, let serial := (blankPath.append make).append (answer (offer q) e)
        Executes step blankPath x d ∧ bit q d = false ∧
        Executes step make d e ∧ bit q e = true ∧ answer (offer q) e = guarded q ∧
        Executes step serial x (Action123.next e) ∧
        value ((Action123.next e).2.2 2) = !(value (s.2.2 2)) ∧
        satisfies C hr e ∧ satisfies C hr (Action123.next e) ∧
        charge serial = insert k keys ∧ (∀ ε, bill86 ε serial = 4*ε) ∧
        (InClass C gTwo x ⟨gTwo,serial⟩ ↔ 4 ≤ cap C gTwo) ∧
        ∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,serial.append u⟩ ↔
          (∃ v, Executes step u (Action123.next e) v) ∧
          calibration gTwo (insert k keys ∪ charge u) ≤ cap C gTwo := by
  intro x y pre s
  obtain ⟨present,member,ad,used,full,routes,q,_,fresh,blank,_,_,paid,price,_,z,made,lit,_,_,_,met,_,_⟩ :=
    Whole119.named119 C hc hr side b m
  let k := probeKey .first q
  let make : Word Fr gTwo gTwo := test .first q
  let pos := (pre.append make).append (answer (offer q) z)
  let neg := pre.append (answer (offer q) s)
  have stepped : Executes step pre x s := (routes .onward).1
  have spent : charge pre = keys := (routes .onward).2.2.2.1
  have dark : bit q s = false := (blank .onward).1
  have pick0 : answer (offer q) s = twice := by simp [choice,dark]
  have pick1 : answer (offer q) z = guarded q := by simp [choice,lit]
  have installed : Executes step (pre.append make) x z :=
    (executes_append step _ _ _ _).mpr ⟨s,stepped,made⟩
  have mem : z.2 = s.2 := by rw [((Record119.writeIff q s z).mp made).2]; rfl
  have go0 : Executes step neg x (Action123.next (Action123.next s)) := by
    change Executes step (pre.append (answer (offer q) s)) x _
    rw [pick0]
    exact (executes_append step _ _ _ _).mpr ⟨s,stepped,runTwice s⟩
  have go1 : Executes step pos x (Action123.next z) := by
    change Executes step ((pre.append make).append (answer (offer q) z)) x _
    rw [pick1]
    exact (executes_append step _ _ _ _).mpr ⟨z,installed,(gated q _ _).mpr ⟨lit,rfl⟩⟩
  have cost0 : charge neg = keys := by
    change charge (pre.append (answer (offer q) s)) = keys
    rw [pick0,charge_append,spent,Finset.union_eq_left.mpr costTwice]
  have makeCost : charge make = {k} := Record119.readCharge q
  have through : charge (pre.append make) = insert k keys := by
    rw [charge_append,spent,makeCost,Finset.union_comm,Finset.singleton_union]
  have cost1 : charge pos = insert k keys := by
    change charge ((pre.append make).append (answer (offer q) z)) = _
    rw [pick1,Action123.guarded,charge_append,through,charge_append,Record119.readCharge]
    apply Finset.union_eq_left.mpr
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (moveCost.trans (Finset.subset_insert _ _))
  have served0 := (routes .onward).2.2.1
  have negBudget : calibration gTwo keys ≤ cap C gTwo := by
    have h := (routes .onward).2.1.2
    change calibration gTwo (charge pre) ≤ _ at h
    rwa [spent] at h
  have four : calibration gTwo (insert k keys) = 4 := by
    have h := price 1
    have billed : charge ((pre.append make).append (read q)) = insert k keys := paid
    change 1 * calibration gTwo (charge ((pre.append make).append (read q))) = 4*1 at h
    simpa only [one_mul,mul_one,billed] using h
  have priced (ε : NNReal) : bill86 ε neg = 3*ε := by
    have h := (routes .onward).2.2.2.2 ε
    change ε * calibration gTwo (charge pre) = 3*ε at h
    change ε * calibration gTwo (charge neg) = 3*ε
    rwa [cost0,← spent]
  refine ⟨present,member,ad,used,full,routes,q,z,fresh,dark,lit,installed,mem,pick0,pick1,go0,go1,
    ?_,?_,keepsTask C hr _ (keepsTask C hr _ served0),keepsTask C hr _ met,cost0,cost1,
    ?_,?_,?_,?_,?_,?_⟩
  · simp only [nextValue,Bool.not_not]
  · rw [nextValue,mem]
  · change insert k (charge neg) = charge pos
    rw [cost0,cost1]
  · change calibration gTwo (insert k (charge neg)) = 4
    simpa only [cost0] using four
  · intro ε
    refine ⟨priced ε,?_⟩
    change ε * calibration gTwo (charge pos) = 4*ε
    rw [cost1,four,mul_comm]
  · exact ⟨⟨_,go0⟩,by change calibration gTwo (charge neg) ≤ _; rwa [cost0]⟩
  · change ((∃ v, Executes step pos x v) ∧ calibration gTwo (charge pos) ≤ _) ↔ _
    rw [cost1,four]
    exact and_iff_right ⟨_,go1⟩
  · let d := Action123.next (Action123.next s)
    let e := Record119.written q d
    let serial := (neg.append make).append (answer (offer q) e)
    have makeD : Executes step make d e :=
      (Record119.writeIff q d e).mpr ⟨((Record119.writeIff q s z).mp made).1,rfl⟩
    have on := (Record119.afterWrite q makeD).1
    have selected : answer (offer q) e = guarded q := by simp [choice,on]
    have setD := (executes_append step _ _ _ _).mpr ⟨d,go0,makeD⟩
    have serialRun : Executes step serial x (Action123.next e) := by
      change Executes step ((neg.append make).append (answer (offer q) e)) x _
      rw [selected]
      exact (executes_append step _ _ _ _).mpr ⟨e,setD,(gated q _ _).mpr ⟨on,rfl⟩⟩
    have commuted : e = Action123.next (Action123.next z) := by
      rw [((Record119.writeIff q s z).mp made).2]
      rfl
    have metE : satisfies C hr e := commuted ▸ keepsTask C hr _ (keepsTask C hr _ met)
    have negMakeCost : charge (neg.append make) = insert k keys := by
      rw [charge_append,cost0,makeCost,Finset.union_comm,Finset.singleton_union]
    have serialCost : charge serial = insert k keys := by
      change charge ((neg.append make).append (answer (offer q) e)) = _
      rw [selected,Action123.guarded,charge_append,negMakeCost,charge_append,Record119.readCharge]
      exact Finset.union_eq_left.mpr (Finset.union_subset
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (moveCost.trans (Finset.subset_insert _ _)))
    refine ⟨d,e,go0,dark,makeD,on,selected,serialRun,?_,metE,keepsTask C hr _ metE,serialCost,?_,?_,?_⟩
    · rw [commuted]
      simp only [nextValue,Bool.not_not,mem]
    · intro ε
      change ε * calibration gTwo (charge serial) = 4*ε
      rw [serialCost,four,mul_comm]
    · change ((∃ v, Executes step serial x v) ∧ calibration gTwo (charge serial) ≤ _) ↔ _
      rw [serialCost,four]
      exact and_iff_right ⟨_,serialRun⟩
    · intro j u
      change ((∃ v, Executes step (serial.append u) x v) ∧
        calibration gTwo (charge (serial.append u)) ≤ _) ↔ _
      rw [charge_append,serialCost]
      apply and_congr_left
      intro _
      constructor
      · rintro ⟨v,whole⟩
        obtain ⟨t,first,tail⟩ := (executes_append step _ _ _ _).mp whole
        have eq := (Pair083.reached83 serial first).symm.trans (Pair083.reached83 serial serialRun)
        exact ⟨v,eq ▸ tail⟩
      · rintro ⟨v,tail⟩
        exact ⟨v,(executes_append step _ _ _ _).mpr ⟨_,serialRun,tail⟩⟩

end Seeker.Policy123
