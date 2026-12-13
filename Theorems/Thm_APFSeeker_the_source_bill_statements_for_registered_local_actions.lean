/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_source_bill_statements_for_registered_local_actions
title: Source bill in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceBill146.lean and its original source and build records.
statement: Establishes source bill results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSourceBillForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls)

open Seeker.TwoHomes145 (remote closed checked extra)

namespace Seeker.SourceCut146

theorem price (w : Bool) (p : V3) (s : Bool) : charge (acquire w p s) = {wayKey w p s} := by
  simp [acquire,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE,wayKey]

theorem totalKeys (w : Bool) (p q : V3) (s t : Bool) : charge (history w p q s t) = used w p q s t := by
  rw [history,charge_append,TwoHomes145.rereadKeys,pairWord,charge_append,price,price]
  ext r
  simp only [Finset.mem_union,Finset.mem_singleton,used,Finset.mem_insert]
  tauto

private theorem newWay (w : Bool) (p : V3) (s : Bool) : wayKey w p s ∉ insert extra keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [wayKey,extra,TiedGrid.wayRec,pairKey,TiedGrid.pairRec,inlE,inrE]

private theorem otherKey (w : Bool) (p q : V3) (s t : Bool) : wayKey (!w) q t ≠ wayKey w p s := by
  cases w <;> simp [wayKey,TiedGrid.wayRec,TwoWaysGrid.recAt]

theorem size (w : Bool) (p q : V3) (s t : Bool) : calibration gTwo (used w p q s t) = 6 := by
  have fresh : wayKey (!w) q t ∉ insert (wayKey w p s) (insert extra keys) :=
    fun h => (Finset.mem_insert.mp h).elim (otherKey w p q s t) (newWay (!w) q t)
  have four := TwoHomes145.size
  change (((insert extra keys).card : Nat) : NNReal) = 4 at four
  change (((insert (wayKey (!w) q t) (insert (wayKey w p s) (insert extra keys))).card : Nat) : NNReal) = 6
  rw [Finset.card_insert_of_notMem fresh,Finset.card_insert_of_notMem (newWay w p s),Nat.cast_add,Nat.cast_add,four]
  norm_num

theorem keepFamily (C : NNReal) (hr : Respects C) (h : V3) (x : Room) (w : Bool) (p : V3) (s : Bool)
    (ok : ∀ t ∈ (alignTwo C hr h).carried, t.val (cls C x) = true) :
    ∀ t ∈ (alignTwo C hr h).carried, t.val (cls C (response w p s x)) = true := by
  intro t ht
  have old := ok t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (response w p s x) = true
  change d.val x = true at old
  rcases Finset.mem_insert.mp hd with e | member
  · subst d
    change Function.update x.1.1 (TiedGrid.wayRec w (0,0) p s) true (pairKey h) = true
    rw [Function.update_of_ne (by intro e; cases e)]
    exact old
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    exact old

theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Seeker.Contact.Memory)
    (w : Bool) (p q : V3) (s t : Bool) :
    let x := FirstPairRecord.start site b m
    let z := doneRoom m w p q s t
    let word := history w p q s t
    (InClass C gTwo x ⟨gTwo,word⟩ ↔ (p = remote ∧ q = remote ∧ t = !s) ∧ 6 ≤ cap C gTwo) ∧
    (p = remote → q = remote → t = !s →
      Executes step word x z ∧
      (∀ a, a = site ∨ a = remote → ∀ d ∈ (alignTwo C hr a).carried, d.val (cls C z) = true) ∧
      (∀ ε, Price086.bill86 ε word = 6*ε) ∧
      (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j, word.append u⟩ ↔
        (∃ v, Executes step u z v) ∧ calibration gTwo (used w p q s t ∪ charge u) ≤ cap C gTwo)) := by
  intro x z word
  obtain ⟨earlier,tasks,_,_,future⟩ := TwoHomes145.observed C hc hr b m
  have form : (∃ v, Executes step (pairWord w p q s t) (closed m) v) ↔ p = remote ∧ q = remote ∧ t = !s := by
    constructor
    · rintro ⟨v,h⟩
      exact ((pairIff _ _ _ _ _ _ _).mp h).1
    · intro h
      exact ⟨_,(pairIff _ _ _ _ _ _ _).mpr ⟨h,rfl⟩⟩
  have prices : insert extra keys ∪ charge (pairWord w p q s t) = used w p q s t := by
    rw [← TwoHomes145.rereadKeys,← charge_append]
    exact totalKeys _ _ _ _ _
  constructor
  · exact (future (pairWord w p q s t)).trans (by rw [form,prices,size])
  · intro atP atQ contraSide
    have ran : Executes step word x z := (executes_append step _ _ _ _).mpr
      ⟨_,earlier,(pairIff _ _ _ _ _ _ _).mpr ⟨⟨atP,atQ,contraSide⟩,rfl⟩⟩
    refine ⟨ran,fun a ha => keepFamily C hr a _ _ _ _ (keepFamily C hr a _ _ _ _ (tasks a ha)),?_,?_⟩
    · intro ε
      change ε * calibration gTwo (charge (history w p q s t)) = _
      rw [totalKeys,size,mul_comm]
    · intro j u
      simpa only [word,totalKeys] using Close124.fitsAfter C word ran u

end Seeker.SourceCut146
