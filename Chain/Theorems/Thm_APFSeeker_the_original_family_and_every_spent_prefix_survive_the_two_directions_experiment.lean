/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_original_family_and_every_spent_prefix_survive_the_two_directions_experiment
title: A test preserving the old marks and pair entry retains the full task with both future guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: A test preserving the old marks and pair entry retains the full task with both future guards. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_unfiltered_hops_keep_the_three_original_keys_and_recording_both_directions_costs_five

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem keptTask (C : NNReal) (hr : Respects C) (x y : Room)
    (ok : Return.satisfies C hr x)
    (book : y.1.1 (TiedGrid.pairRec (0,0) site false) =
      x.1.1 (TiedGrid.pairRec (0,0) site false)) (wire : y.2 = x.2) :
    Return.satisfies C hr y := by
  intro t ht
  have h := ok t ht
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
  change v.val x = true at h
  change v.val y = true
  rcases Finset.mem_insert.mp hv with he | he
  · subst v
    change y.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [book]
    exact h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    change APFMark.Inside.sideAt twoModulators.dims twoModulators.content i y.2 = true
    rw [wire]
    exact h

theorem notPair (s : St both) (w a : Bool) :
    (after s w a).1.1 (TiedGrid.pairRec (0,0) site false) =
      s.1.1 (TiedGrid.pairRec (0,0) site false) :=
  by
    change Function.update s.1.1 (entry w a) true (TiedGrid.pairRec (0,0) site false) = _
    rw [Function.update_of_ne (by intro e; cases e)]

theorem complete (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Bool)
    (u : Word Fr both both) (s : St both) (e : Executes step u here s)
    (hp : s.1.1 (TiedGrid.pairRec (0,0) site false) = here.1.1 (TiedGrid.pairRec (0,0) site false))
    (hm : s.2 = here.2)
    (paid : Finset (Rec gTwo)) (n : NNReal)
    (hpaid : charge ((launch.append u).append close) = paid)
    (hn : calibration gTwo paid = n) :
    let w := (launch.append u).append close
    Executes step w (start k) (endRoom s) ∧ Return.satisfies C hr (endRoom s) ∧
    charge w = paid ∧ (∀ ε, bill86 ε w = n * ε) ∧
    (InClass C gTwo (start k) ⟨gTwo,w⟩ ↔ n ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t), InClass C gTwo (start k) ⟨t,w.append v⟩ ↔
      (∃ z, Executes step v (endRoom s) z) ∧ calibration gTwo (paid ∪ charge v) ≤ cap C gTwo := by
  intro w
  have ex : Executes step w (start k) (endRoom s) :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,onTrial C hc hr k,e⟩,(finish s).1⟩
  have met := (Homes223.original C hc hr k).2.2.2.2.2.2.2.2.1
  exact ⟨ex,keptTask C hr _ _ met hp hm,hpaid,Relative225.price C _ _ _ ex paid hpaid n hn⟩

end Seeker.Fork240
