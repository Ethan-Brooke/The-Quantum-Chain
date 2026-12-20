/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_two_full_home_tasks_survive_each_reference_and_signal_operation
title: The complete task at both homes survives every flight and every first way selection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: The complete task at both homes survives every flight and every first way selection. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_flight_make_and_reread_of_one_column_has_exactly_one_address

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem fullOf (C : NNReal) (hr : Respects C) (x y : Room) (ok : full C hr x)
    (book : ∀ p, y.1.1 (TiedGrid.pairRec (0,0) p false) =
      x.1.1 (TiedGrid.pairRec (0,0) p false)) (wire : y.2 = x.2) :
    full C hr y := by
  intro p hp t ht
  have h := ok p hp t ht
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
  change v.val x = true at h
  change v.val y = true
  rcases Finset.mem_insert.mp hv with he | he
  · subst v
    change y.1.1 (TiedGrid.pairRec (0,0) p false) = true
    rw [book]
    exact h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    change APFMark.Inside.sideAt APFMark.Inside.twoModulators.dims
      APFMark.Inside.twoModulators.content i y.2 = true
    rw [wire]
    exact h

theorem fullMove {C : NNReal} {hr : Respects C} {x : Room} (h : full C hr x) :
    full C hr (move x) := fullOf C hr x (move x) h (fun _ => rfl) rfl

theorem fullPut {C : NNReal} {hr : Respects C} {x : Room} (h : full C hr x) (p : V3) (a : Bool) :
    full C hr (put p a x) := by
  apply fullOf C hr x (put p a x) h _ rfl
  intro q
  change Function.update x.1.1 (addr p a) true (TiedGrid.pairRec (0,0) q false) = _
  rw [Function.update_of_ne (by intro e; cases e)]

theorem fullBack {C : NNReal} {hr : Respects C} {x : Room} (h : full C hr x) :
    full C hr (back x) := fullMove (fullPut (fullMove h) bend true)

theorem fullSource (C : NNReal) (hr : Respects C) (m : Memory) :
    full C hr (source m) := by
  unfold source middle
  exact fullBack (fullPut (fullBack (First224.firstTask C hr true m)) site false)

theorem fullStop (C : NNReal) (hr : Respects C) (a : Bool) (m : Memory) :
    full C hr (stop a m) := by
  unfold stop launch
  exact fullMove (fullPut (fullSource C hr m) site a)

end Seeker.Relative225
