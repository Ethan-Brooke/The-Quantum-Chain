/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_address_statements_for_registered_local_actions
title: Address in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Address146.lean and its original source and build records.
statement: Establishes address results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheAddressForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room)

open Seeker.HomeMove146 (localWord out)

namespace Seeker.Address146

theorem guard (p : V3) (a : Bool) (s z : Room) :
    Executes step (move p a) s z ↔ s.1.1 (wayKey p a) = true ∧
    s.1.1 (pairKey p) = true ∧ z = out a s := by
  constructor
  · rintro ⟨v,⟨bit,rfl⟩,ran⟩
    exact ⟨bit,(HomeMove146.exec p a s z).mp ran⟩
  · rintro ⟨bit,home,rfl⟩
    exact ⟨s,⟨bit,rfl⟩,(HomeMove146.exec p a s _).mpr ⟨home,rfl⟩⟩

theorem cost (p : V3) (a : Bool) :
    charge (move p a) = insert (key p a) (resource gTwo (pKeepTwo p).val) := by
  change (keptFrag gTwo _ _ (fragment p a) ∪ charge (localWord p a)) = _
  rw [HomeMove146.cost]
  simp [fragment,keptFrag,TiedGrid.kf,inlE,key,wayKey]

theorem full (C : NNReal) (hr : Respects C) (p : V3) (a : Bool) :
    prot p a ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried := by
  intro t ht
  obtain ⟨s,subset,⟨r,mem,reads⟩,_⟩ := ServingMotion.in_full_joint C hr p t ht
  have good : r ∈ maint gTwo (prot p a) := by
    change r ∈ charge (move p a)
    rw [cost]
    exact Finset.mem_insert_of_mem (subset mem)
  exact ⟨supportOf gTwo (prot p a) _,fun _ h => h.1,⟨r,⟨good,reads⟩,reads⟩,rfl⟩

theorem outsideOriginal (p q : V3) (a : Bool) : dist p a ∉ heldTwo q := by
  intro h
  have off : (dist p a).val (occTwo q) = false := rfl
  rcases Finset.mem_insert.mp h with eq | inMarks
  · rw [eq] at off
    have on : (dGridTwo q).val (occTwo q) = true := decide_eq_true rfl
    exact Bool.noConfusion (on.symm.trans off)
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp inMarks
    rw [← eq] at off
    have on : (dMarksTwo i).val (occTwo q) = true :=
      (ServingMotion.start_side q Finset.univ i).trans (decide_eq_true (Finset.mem_univ _))
    exact Bool.noConfusion (on.symm.trans off)

theorem books (a : Bool) (s : Room) : (out a s).1.1 = s.1.1 := by cases a <;> rfl

theorem commutes (s : Room) : out true (out false s) = out false (out true s) := by
  have commuteKeeper (a : Bool) (r : Room) : FieldLap130.afterLap a (ServingMotion.finish r) =
      ServingMotion.finish (FieldLap130.afterLap a r) := by cases a <;> rfl
  simp only [out,commuteKeeper,FieldLap130.lapsCommute]

end Seeker.Address146
