/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_fused_tap_statements_for_modulator_identification
title: Fused tap in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, FusedTap150.lean and its original source and build records.
statement: Establishes fused tap results for modulator identification, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheFusedTapForModulatorIdentification

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFMark.Inside

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Split150 (tick ringWire)

namespace Seeker.FusedTap150

theorem bit (k : Fin 2) (mask : Fin 18 → Bool) (h : opens k mask) (s : Room) (j : Fin 18) :
    value ((act (start k mask) s).2.2 j) = true ↔
    value ((act (tick k) s).2.2 j) = !(mask j) := by
  change value (drawCell twoModulators.dims s.2 (if mask j then uncross ((ringWire k).2 j) else _)) = true ↔
    value (drawCell twoModulators.dims s.2 ((ringWire k).2 j)) = _
  cases hm : mask j with
  | false => rfl
  | true =>
    obtain ⟨e,he⟩ := h j hm
    rw [he]
    change value (drawCell _ s.2 e) = true ↔ (!(value (drawCell _ s.2 e))) = false
    cases value (drawCell _ s.2 e) <;> decide

theorem finish (k : Fin 2) (mask : Fin 18 → Bool) (h : opens k mask) (s : Room) :
    act (close mask) (act (start k mask) s) = act (tick k) s := by
  let u := act (start k mask) s
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    exact a_listed_cell_drawn_is_that_cell twoModulators.dims u.2 i
  · funext j
    have get : drawCell twoModulators.dims u.2 (.var (2+j.val)) = u.2.2 j :=
      a_cell_off_the_list_drawn_is_that_cell twoModulators.dims u.2 j
    change drawCell _ u.2 (if mask j then .cross (.var (2+j.val)) else .var (2+j.val)) = _
    cases hm : mask j with
    | false =>
      rw [if_neg (by decide : false ≠ true),get]
      change drawCell _ s.2 (if mask j then _ else _) = _
      rw [hm]
      rfl
    | true =>
      obtain ⟨e,he⟩ := h j hm
      change Form.cross (drawCell _ u.2 (.var (2+j.val))) = drawCell _ s.2 ((ringWire k).2 j)
      rw [get,he]
      change Form.cross (drawCell _ s.2 (if mask j then uncross ((ringWire k).2 j) else _)) = _
      rw [hm,he]
      rfl

theorem sensorsIff (js : List (Fin 18)) (s t : Room) :
    Executes step (sensors js) s t ↔ (∀ j ∈ js, value (s.2.2 j) = true) ∧ t = s := by
  induction js generalizing s t with
  | nil =>
    change s = t ↔ _
    exact ⟨fun e => ⟨fun _ he => (List.not_mem_nil he).elim,e.symm⟩,fun h => h.2.symm⟩
  | cons j js ih =>
    change Executes step ((Tap150.test j).append (sensors js)) s t ↔ _
    rw [executes_append]
    constructor
    · rintro ⟨u,hu,hv⟩
      obtain ⟨hj,e⟩ := (Tap150.runIff j s u).1 hu
      subst u
      obtain ⟨hs,he⟩ := (ih s t).1 hv
      exact ⟨List.forall_mem_cons.mpr ⟨hj,hs⟩,he⟩
    · rintro ⟨hs,he⟩
      obtain ⟨hj,ht⟩ := List.forall_mem_cons.mp hs
      exact ⟨s,(Tap150.runIff j s s).2 ⟨hj,rfl⟩,(ih s t).2 ⟨ht,he⟩⟩

theorem runIff (k : Fin 2) (mask : Fin 18 → Bool) (h : opens k mask) (js : List (Fin 18))
    (s t : Room) :
    Executes step (observe k mask js) s t ↔
      (∀ j ∈ js, value ((act (tick k) s).2.2 j) = !(mask j)) ∧ t = act (tick k) s := by
  let u := act (start k mask) s
  constructor
  · rintro ⟨v,⟨_,hv⟩,rest⟩
    change v = u at hv
    subst v
    obtain ⟨v,scan,last⟩ := (executes_append step _ _ _ _).1 rest
    obtain ⟨yes,hv⟩ := (sensorsIff js u v).1 scan
    subst v
    obtain ⟨w,⟨_,hw⟩,ht⟩ := last
    change w = t at ht
    exact ⟨fun j hj => (bit k mask h s j).1 (yes j hj), ht.symm.trans (hw.trans (finish k mask h s))⟩
  · rintro ⟨yes,ht⟩
    subst t
    refine ⟨u,⟨trivial,rfl⟩,(executes_append step _ _ _ _).2 ⟨u,?_,?_⟩⟩
    · exact (sensorsIff js u u).2 ⟨fun j hj => (bit k mask h s j).2 (yes j hj),rfl⟩
    · exact ⟨_,⟨trivial,rfl⟩,finish k mask h s⟩

theorem cost (k : Fin 2) (mask : Fin 18 → Bool) (js : List (Fin 18)) :
    charge (observe k mask js) ⊆ keys := by
  have hs : charge (sensors js) ⊆ keys := by
    induction js with
    | nil => exact Finset.empty_subset _
    | cons j js ih =>
      change charge ((Tap150.test j).append _) ⊆ _
      rw [charge_append]
      exact Finset.union_subset (Tap150.cost j) ih
  change keptFrag gTwo gTwo gTwo (start k mask) ∪ charge ((sensors js).append (.single (close mask))) ⊆ _
  rw [charge_append]
  refine Finset.union_subset (Dispatch.wireCost _) (Finset.union_subset hs ?_)
  change keptFrag gTwo gTwo gTwo (close mask) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

private theorem portInj (k : Fin 2) : Function.Injective (port k) := by
  intro a b h
  have hh := congrArg Fin.val h
  unfold port at hh
  split at hh <;> exact Fin.ext (Nat.add_left_cancel hh)

theorem maskAt (k : Fin 2) (want : Fin 8 → Bool) (i : Fin 8) :
    gateMask k want (port k i) = !(want i) := by
  have hu : (∃ a, port k a = port k i ∧ want a = false) ↔ want i = false :=
    ⟨fun ⟨a,h,ha⟩ => (portInj k h) ▸ ha, fun hi => ⟨i,rfl,hi⟩⟩
  simp only [gateMask,hu]
  cases want i <;> decide

theorem gateOpens (k : Fin 2) (want : Fin 8 → Bool) : opens k (gateMask k want) := by
  intro j hj
  obtain ⟨i,hi,_⟩ := of_decide_eq_true hj
  subst j
  exact ⟨uncross ((ringWire k).2 (port k i)),by fin_cases k <;> fin_cases i <;> rfl⟩

theorem vector (k : Fin 2) (want : Fin 8 → Bool) (is : List (Fin 8)) (s t : Room) :
    Executes step (observe k (gateMask k want) (is.map (port k))) s t ↔
    (∀ i ∈ is, value ((act (tick k) s).2.2 (port k i)) = want i) ∧ t = act (tick k) s := by
  rw [runIff k _ (gateOpens k want)]
  simp only [List.forall_mem_map, maskAt,Bool.not_not]

end Seeker.FusedTap150
