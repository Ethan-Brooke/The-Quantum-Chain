/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_identity_statements_for_service_at_two_homes
title: Identity in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Identity145.lean and its original source and build records.
statement: Establishes identity results for service at two homes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_reread_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls)

namespace Seeker.TwoHomes145

theorem intersection (p q : V3) (h : p ≠ q) :
    heldTwo p ∩ heldTwo q = Finset.univ.image dMarksTwo := by
  classical
  ext d
  constructor
  · intro both
    obtain ⟨atP,atQ⟩ := Finset.mem_inter.mp both
    rcases Finset.mem_insert.mp atP with e | inMarks
    · subst d
      exact False.elim (h ((Anchored130.heldHome p q).mp atQ))
    · exact inMarks
  · exact fun member => Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem member, Finset.mem_insert_of_mem member⟩

theorem queryIff (p : V3) (x y : Room) :
    Executes step (readHome p) x y ↔ x.1.1 (pairKey p) = true ∧ x = y := by
  constructor
  · rintro ⟨z,⟨h,rfl⟩,e⟩
    exact ⟨h,e⟩
  · rintro ⟨h,rfl⟩
    exact reread _ _ h

theorem pairQueryIff (x y : Room) : Executes step again x y ↔
    x.1.1 (pairKey remote) = true ∧ x.1.1 (pairKey site) = true ∧ x = y := by
  rw [again,executes_append]
  constructor
  · rintro ⟨v,a,b⟩
    obtain ⟨p,rfl⟩ := (queryIff _ _ _).mp a
    exact ⟨p,(queryIff _ _ _).mp b⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,reread _ _ a,reread _ _ b⟩

theorem notEitherCarrier (C : NNReal) (hr : Respects C) (m : Seeker.Contact.Memory)
    (capacity : 4 ≤ cap C gTwo) (p : V3) (hp : p = site ∨ p = remote) :
    cls C (closed m) ≠ (alignTwo C hr p).carrier := by
  let w : WordFrom Fr gTwo := ⟨gTwo,again⟩
  let ask : APFB01.PhysicalState (InClass C gTwo) → Prop :=
    Quot.lift (fun x : Room => InClass C gTwo x w) (by intro x y e; exact congrFun e w)
  have two : calibration gTwo (charge again) = 2 := by
    rw [again,OccupiedFlight.charge_append,singleBill,singleBill]
    change (((({Sum.inl (pairKey remote)} : Finset (Rec gTwo)) ∪ {Sum.inl (pairKey site)}).card : Nat) : NNReal) = 2
    norm_num [Finset.singleton_union, Finset.card_insert_of_notMem, pairKey, TiedGrid.pairRec, remote, site]
  have yes : InClass C gTwo (closed m) w :=
    ⟨⟨_,bothReads m⟩,by
      change calibration gTwo (charge again) ≤ _
      rw [two]
      exact le_trans (by norm_num : (2 : NNReal) ≤ 4) capacity⟩
  intro same
  have eq := congrArg ask same
  change InClass C gTwo (closed m) w = InClass C gTwo (occTwo p) w at eq
  obtain ⟨z,ran⟩ := (eq.mp yes).1
  obtain ⟨new,old,_⟩ := (pairQueryIff _ _).mp ran
  rcases hp with rfl | rfl
  · exact Bool.noConfusion new
  · exact Bool.noConfusion old

end Seeker.TwoHomes145
