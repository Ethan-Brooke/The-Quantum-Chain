/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_two_positive_checks_execute_exactly_when_the_selected_joint_component_is_nonzero
title: Testing a pair of directions on an unfiltered arrival reads the support of one joint component
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Testing a pair of directions on an unfiltered arrival reads the support of one joint component. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoUnfilteredHopsOfTheOriginalServedField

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

theorem keeps (s : St both) (w a : Bool) : (after s w a).1.1 (entry w a) = true := by
  change Function.update s.1.1 (entry w a) true (entry w a) = true
  exact Function.update_self ..

theorem bothKept (s : St both) (a b : Bool) :
    (last s a b).1.1 (entry true a) = true ∧
    (last s a b).1.1 (entry false b) = true := by
  refine ⟨?_,keeps ..⟩
  change Function.update (first s a).1.1 (entry false b) true (entry true a) = true
  rw [Function.update_of_ne (by intro e; cases e)]
  exact keeps ..

theorem firstRun (s : St both) (a : Bool) (h : runs (takeSide true a) s) :
    Executes step (singleTest a) s (first s a) :=
  ⟨_,⟨h,rfl⟩,_,⟨keeps ..,rfl⟩,rfl⟩

theorem secondOpen (s : St both) (a b : Bool) :
    runs (takeSide false b) (first s a) ↔
    TwoWays.secondOpen b (TwoWays.gainFirst a (s.1.2 (pos a) (pos b))) := by
  change (∃ p, TwoWays.secondOpen b
    (TwoWaysGrid.madeFirstF (pos a) a s.1.2 p (pos b))) ↔ _
  constructor
  · rintro ⟨p,h⟩
    by_cases hp : p = pos a
    · subst p
      simpa only [TwoWaysGrid.madeFirstF,if_true] using h
    · simp only [TwoWaysGrid.madeFirstF,if_neg hp] at h
      cases b <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at h
  · exact fun h => ⟨pos a,by simpa only [TwoWaysGrid.madeFirstF,if_true] using h⟩

theorem allowsFirst (a b : Bool) (j : TwoWays.Joint2)
    (h : TwoWays.secondOpen b (TwoWays.gainFirst a j)) : TwoWays.firstOpen a j := by
  cases a <;> intro e <;> cases b <;>
    simp [TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen] at e h <;>
    simp [e] at h

theorem readIff (s : St both) (a b : Bool) (z : St both) :
    Executes step (test a b) s z ↔
      TwoWays.secondOpen b (TwoWays.gainFirst a (s.1.2 (pos a) (pos b))) ∧ z = last s a b := by
  rw [test,executes_append]
  constructor
  · rintro ⟨y,⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,e⟩,more⟩
    cases e
    obtain ⟨_,⟨h,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,e⟩ := more
    cases e
    exact ⟨(secondOpen s a b).mp h,rfl⟩
  · rintro ⟨h,rfl⟩
    have go : runs (takeSide true a) s := ⟨pos b,allowsFirst a b _ h⟩
    exact ⟨_,firstRun s a go,_,⟨(secondOpen s a b).mpr h,rfl⟩,_,
      ⟨(bothKept s a b).2,rfl⟩,_,⟨(bothKept s a b).1,rfl⟩,rfl⟩

end Seeker.Fork240
