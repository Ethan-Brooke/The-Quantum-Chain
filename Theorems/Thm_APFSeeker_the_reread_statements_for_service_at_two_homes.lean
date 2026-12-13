/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_reread_statements_for_service_at_two_homes
title: Reread in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Reread145.lean and its original source and build records.
statement: Establishes reread results for service at two homes, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheRereadForServiceAtTwoHomes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls)

namespace Seeker.TwoHomes145

theorem reread (p : V3) (s : Room) (h : s.1.1 (pairKey p) = true) :
    Executes step (readHome p) s s := ⟨s,⟨h,rfl⟩,rfl⟩

theorem bothReads (m : Seeker.Contact.Memory) : Executes step again (closed m) (closed m) :=
  (executes_append step _ _ _ _).2 ⟨_,reread remote _ (keptAtBoth m).2.2,reread site _ (keptAtBoth m).2.1⟩

theorem singleBill (p : V3) : charge (readHome p) = {Sum.inl (pairKey p)} := by
  simp [readHome, Word.single, charge, keptByFragments, keptFrag, TiedGrid.kf, inlE, pairKey]

theorem rereadKeys : charge checked = insert extra keys := by
  have old : (Sum.inl (pairKey site) : Rec gTwo) ∈ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide
  rw [checked,charge_append,wholeKeys,again,charge_append,singleBill,singleBill]
  apply Finset.union_eq_left.mpr
  intro k hk
  rcases Finset.mem_union.mp hk with h | h
  · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))
  · rw [Finset.mem_singleton.mp h]
    exact Finset.mem_insert_of_mem old

theorem observed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site b m
    let z := closed m
    Executes step checked x z ∧
    (∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C z) = true) ∧
    (∀ ε, Price086.bill86 ε checked = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,checked⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,checked.append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (insert extra keys ∪ charge u) ≤ cap C gTwo) := by
  intro x z
  obtain ⟨_,_,_,_,_,_,_,ran,met,_,_,_,_,_⟩ := twoHomes C hc hr b m
  have total : Executes step checked x z := (executes_append step _ _ _ _).2 ⟨_,ran,bothReads m⟩
  refine ⟨total,met,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge checked) = _
    rw [rereadKeys,size,mul_comm]
  · change ((∃ t, Executes step checked x t) ∧ calibration gTwo (charge checked) ≤ _) ↔ _
    rw [rereadKeys,size,and_iff_right ⟨_,total⟩]
  · intro j u
    simpa only [rereadKeys] using Close124.fitsAfter C checked total u

theorem oldFieldAfterWrite (m : Seeker.Contact.Memory) :
    (closed m).1.2 site site = TwoWaysGrid.zeroJ :=
  (Anchored130.writerClearsOther remote site (by decide) (makes m)).1

end Seeker.TwoHomes145
