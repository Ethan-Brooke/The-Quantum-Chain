/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_home_move_statements_for_registered_local_actions
title: Home move in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, HomeMove146.lean and its original source and build records.
statement: Establishes home move results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheHomeMoveForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.FieldLap130 (lap afterLap singleLap)

open Seeker.Dispatch (Room)

namespace Seeker.HomeMove146

theorem cost (p : V3) (a : Bool) : charge (localWord p a) = resource gTwo (pKeepTwo p).val := by
  rw [localWord,charge_append,FieldLap130.cost,Finset.empty_union]
  rfl

theorem fullAt (C : NNReal) (hr : Respects C) (p q : V3) (a : Bool) :
    protocol p a ∈ Retarget.joints C hr gTwo (alignTwo C hr q).carried ↔ p = q := by
  rw [SignRequirement.membership_at_same_records C hr (protocol p a) (pKeepTwo p) (cost p a)]
  constructor
  · intro service
    have sub : (alignTwo C hr q).carried ⊆ (alignTwo C hr p).carried := by
      intro t ht
      let e := Retarget.tasks C hr gTwo
      obtain ⟨s,sub,reads,_⟩ := service t ht
      have h : e t ∈ heldTwo p := (the_occupants_protocol_draws_exactly_the_three p).2
        (e t) trivial ⟨s,sub,reads,trivial⟩
      exact Finset.mem_map.mpr ⟨e t,h,e.symm_apply_apply t⟩
    exact ((Anchored130.carriedSubset C hr q p).mp sub).symm
  · rintro rfl
    exact InstalledUse.full_joint_with_actual_use C hr _

theorem exec (p : V3) (a : Bool) (s z : Room) :
    Executes step (localWord p a) s z ↔ s.1.1 (pairKey p) = true ∧ z = out a s := by
  rw [localWord,executes_append]
  have books : (afterLap a s).1.1 = s.1.1 := by cases a <;> rfl
  constructor
  · rintro ⟨v,h,k⟩
    have eq : v = afterLap a s := by
      cases a <;> obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩ := h <;> rfl
    subst v
    simpa only [books,out] using (ServingMotion.executes_iff p _ _).mp k
  · rintro ⟨on,rfl⟩
    exact ⟨_,FieldLap130.run a _,(ServingMotion.executes_iff p _ _).2 ⟨books ▸ on,rfl⟩⟩

theorem isolated (C : NNReal) (hc : 1 ≤ C) (p q : V3) (a : Bool) :
    InClass C gTwo (occTwo q) (protocol p a).val ↔ p = q := by
  have bounds := (ServingMotion.admitted_from_start C hc p Finset.univ).2
  change ((∃ z, Executes step (localWord p a) (occTwo q) z) ∧
    calibration gTwo (charge (localWord p a)) ≤ _) ↔ _
  rw [cost, and_iff_left bounds]
  constructor
  · rintro ⟨z,h⟩
    have k := ((exec p a _ z).mp h).1
    change decide (pairKey p = pairKey q) = true at k
    simpa [pairKey,TiedGrid.pairRec] using of_decide_eq_true k
  · rintro rfl
    exact ⟨_,(exec _ _ _ _).2 ⟨decide_eq_true rfl,rfl⟩⟩

theorem onProduct (s : Room) (u v : V3 → Num4) (h : s.1.2 = TwoWaysGrid.pairF u v) :
    (out true s).1.2 = TwoWaysGrid.pairF (singleLap u) v ∧
    (out false s).1.2 = TwoWaysGrid.pairF u (singleLap v) := FieldLap130.onProduct s u v h

end Seeker.HomeMove146
