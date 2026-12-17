/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_same_paid_detector_reads_the_reachable_link_on_either_held_knock
title: The positive port tests the changed table at either actual ring setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The positive port tests the changed table at either actual ring setting. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_six_ticks_across_one_changed_link_open_exactly_one_of_the_two_detector_guards
import Theorems.Thm_APFSeeker_one_fresh_record_after_six_linked_ticks_preserves_the_original_task

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

theorem readRun (x : StQ gTwo) (y : StQ gTwo) :
    Executes stepQO check x y ↔ runsQO mk x ∧ y = actQO mk x := by
  constructor
  · rintro ⟨_,⟨h,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    have bitOn : runsQO rd (actQO mk x) := by
      change Function.update x.1.1.1 bit true bit = true
      exact Function.update_self ..
    exact ⟨_,⟨h,rfl⟩,_,⟨bitOn,rfl⟩,rfl⟩

theorem carriedBook (n : Nat) (L : LinksQ) (s : St gTwo) :
    (reached n (liftRoom L s)).1.1.1 = s.1.1 ∧ (reached n (liftRoom L s)).2 = s.2 := by
  have h := Trial142.carried n (liftRoom L s)
  exact ⟨h.1,h.2.1⟩

theorem blank (k : Fin 2) : (served k).1.1 bit = false := rfl

theorem appendCheck (a : Bool) (k : Fin 2) {x : StQ gTwo}
    (prior : Executes stepQO (runTo k) x (arrive a k)) (z : StQ gTwo) :
    Executes stepQO (readAt k) x z ↔ a = true ∧ z = finish a k := by
  rw [readAt,executes_append]
  constructor
  · rintro ⟨m,hf,ht⟩
    have e := Trial142.uniqueEnd _ hf prior
    subst m
    rw [readRun,guard] at ht
    exact ht
  · rintro ⟨ha,rfl⟩
    exact ⟨_,prior,(readRun _ _).mpr ⟨(guard a k).mpr ha,rfl⟩⟩

theorem charges (k : Fin 2) (spent : charge (Knock132.wholeWord k) = keys) :
    charge (runTo k) = keys ∧ charge (readAt k) = paid := by
  have h : charge (runTo k) = keys := by
    have c := charge_append (Knock132.wholeWord k) (flight 6)
    rw [spent,Trial142.flightCharge,Finset.union_empty] at c
    exact c
  refine ⟨h,?_⟩
  rw [readAt,charge_append,h,cost.1,Finset.union_comm,Finset.singleton_union]
  rfl

end Seeker.Link226
