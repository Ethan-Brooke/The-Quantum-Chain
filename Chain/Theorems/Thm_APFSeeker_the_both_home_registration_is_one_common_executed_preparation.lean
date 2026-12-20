/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_both_home_registration_is_one_common_executed_preparation
title: Both upper and lower home records are held before launching the last flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: Both upper and lower home records are held before launching the last flight. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_sides_reload_the_same_nonzero_pair_at_home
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
theorem viaRun (s : Room) (h : s.1.2 = seed ∨ s.1.2 = input false) :
    Executes step via s (back s) ∧ (back s).1.2 = common := by
  have e : runs (mk bend true) (move s) := by
    refine ⟨remote,?_⟩
    change TwoWays.firstOpen true (six s.1.2 bend remote)
    rw [(reload _ h).2]
    exact (by decide : (⟨0,32,0,0⟩ : Num4) ≠ ⟨0,0,0,0⟩)
  constructor
  · apply (executes_append step (flight.append (get bend true)) flight s (back s)).mpr
    refine ⟨put bend true (move s),?_,motion _⟩
    exact (executes_append step flight (get bend true) s _).mpr
      ⟨_,motion s,run _ _ _ e⟩
  · change six (madeFirstF bend true (six s.1.2)) = _
    rw [bendFocus _ h]
    rfl

theorem choose (s : Room) (h : s.1.2 = common) (a : Bool) :
    Executes step (get site a) s (put site a s) ∧ (put site a s).1.2 = input a := by
  constructor
  · apply run
    refine ⟨remote,?_⟩
    change TwoWays.firstOpen a (s.1.2 site remote)
    rw [h,returnValue]
    cases a <;> simp only [TwoWays.firstOpen] <;> decide
  · change madeFirstF site a s.1.2 = _
    rw [h,homeFocus]


theorem backEntry (s : Room) (a : Bool) :
    (back s).1.1 (addr site a) = s.1.1 (addr site a) := by
  change Function.update s.1.1 (addr bend true) true (addr site a) = _
  rw [Function.update_of_ne (by cases a <;> decide : addr site a ≠ addr bend true)]

theorem sourceEntry (m : Memory) (a : Bool) :
    (source m).1.1 (addr site a) = true := by
  rw [source,backEntry]
  cases a
  · exact kept site false (back (cut true m))
  · change Function.update (back (cut true m)).1.1 (addr site false) true
      (addr site true) = true
    rw [Function.update_of_ne (by decide : addr site true ≠ addr site false),backEntry]
    exact (First224.bit true true m).mpr rfl

end Seeker.Relative225
