/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_both_interference_settings_run_after_either_held_knock_at_the_same_whole_price
title: Every choice of actual held knock and launch runs on the same seven keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Every choice of actual held knock and launch runs on the same seven keys. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_held_ring_selects_the_executable_mark_offer_without_selecting_the_field
import Theorems.Thm_APFSeeker_a_fixed_successful_word_cannot_route_the_held_mark_into_the_traveling_field

set_option autoImplicit false

namespace Seeker.Switch226

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFMark.Inside (Wire runWire twoModulators)
open Seeker.Knock132 (after afterMem nativeWord)
open Seeker.Homes223 (base setup ready full)
open Seeker.Held094 (memory94)
open Seeker.Dispatch (keys Room)
open Seeker.Domain089 (context89)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Relative225 (prepare source get seven put move)

open Seeker.Relative225 (price commonStart link choose motion six common arrived fullPut
  fullMove free carried checkCost sevenCount setupCost detect offer)

theorem sub : keys ⊆ seven := by
  intro i h
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))

theorem renewed {C : NNReal} {hr : Respects C} {x y : Room} (h : full C hr x)
    (e : y.1.1 = x.1.1) (own : ∀ i, value (y.2.1 i) = true) : full C hr y := by
  intro p hp t ht
  have good := h p hp t ht
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
  change v.val x = true at good
  change v.val y = true
  rcases Finset.mem_insert.mp hv with a | a
  · subst v
    change y.1.1 (TiedGrid.pairRec (0,0) p false) = true
    rw [e]
    exact good
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
    change APFMark.Inside.sideAt APFMark.Inside.twoModulators.dims
      APFMark.Inside.twoModulators.content i y.2 = true
    simp only [APFMark.Inside.sideAt, own i, Bool.true_or]

theorem atMark (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    Executes step (primed k) (start site b named83) (placed k) ∧
    full C hr (placed k) ∧ (placed k).1.2 = common ∧ charge (primed k) = seven := by
  have s := commonStart C hc hr b
  have a := Held094.setMemory94 base base (source named83)
  have e : Executes step setup (source named83) (ready (source named83)) := a.1
  have paid : charge setup ⊆ seven := Finset.Subset.trans a.2 sub
  have keep : charge (nativeWord k) ⊆ seven := Finset.Subset.trans (Knock132.nativeCost k) sub
  refine ⟨link (link s.1 e) (Knock132.nativeRuns k _),renewed s.2.1 rfl ?_,s.2.2.1,?_⟩
  · intro i
    change value ((afterMem k (memory94 base base)).1 i) = true
    rw [Homes223.cells]
    rfl
  · rw [primed,charge_append,charge_append,setupCost,Finset.union_eq_left.mpr paid,
        Finset.union_eq_left.mpr keep]

theorem driveRun {C : NNReal} {hr : Respects C} (s : Room) (a : Bool)
    (h : full C hr s) (f : s.1.2 = common) :
    Executes step (drive a) s (endOf s a) ∧ full C hr (endOf s a) ∧
    (endOf s a).1.2 = arrived a ∧ charge (drive a) ⊆ seven := by
  have r := choose s f a
  refine ⟨link r.1 (motion _),fullMove (fullPut h site a),congrArg six r.2,?_⟩
  rw [drive,charge_append,checkCost,free,Finset.union_empty]
  exact Finset.singleton_subset_iff.mpr (carried a)

theorem both (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (a : Bool) :
    let x := start site b named83
    let z := endOf (placed k) a
    let w := (primed k).append (drive a)
    Executes step w x z ∧ full C hr z ∧ z.1.2 = arrived a ∧
    (∀ d, (∃ y, Executes step (offer d) z y) ↔ d = a) ∧ charge w = seven ∧
    (∀ ε, bill86 ε w = 7 * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 7 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ y, Executes step u z y) ∧ calibration gTwo (seven ∪ charge u) ≤ cap C gTwo := by
  intro x z w
  obtain ⟨s,t,f,c⟩ := atMark C hc hr b k
  obtain ⟨e,g,v,h⟩ := driveRun (placed k) a t f
  have pay : charge w = seven := by rw [charge_append,c,Finset.union_eq_left.mpr h]
  exact ⟨link s e,g,v,fun d => detect z a d v,pay,price C x z w (link s e) seven pay 7 sevenCount⟩

end Seeker.Switch226
