/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_absence_of_a_same_direction_test_characterizes_the_opposed_pair_left_by_the_writer
title: For any two opposed source entries a dark equal direction test is equivalent to the singlet sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: For any two opposed source entries a dark equal direction test is equivalent to the singlet sign. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_reference_is_copied_with_the_same_value_and_the_other_entry_changes_sign_before_any_making
import Theorems.Thm_APFSeeker_the_two_positive_checks_execute_exactly_when_the_selected_joint_component_is_nonzero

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

/-- Quantify the two complex inputs independently. No relative phase is assumed. -/
theorem support (s : St both) (a b c d : ℤ) (h : s.1.2 = mix (seed a b c d))
    (p q : Bool) :
    (∃ z, Executes step (test p q) s z) ↔
      if p = q then ¬ (c = -a ∧ d = -b) else ¬ (c = a ∧ d = b) := by
  simp only [readIff,exists_eq_right,h]
  obtain ⟨pp,pn,np,nn⟩ := mixedLaw a b c d
  cases p <;> cases q <;>
    simp [pp,pn,np,nn,TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen] <;> omega

theorem oneDark (s : St both) (a b c d : ℤ) (h : s.1.2 = mix (seed a b c d)) (p : Bool) :
    (¬ ∃ z, Executes step (test p p) s z) ↔ c = -a ∧ d = -b := by
  rw [support s a b c d h p p,if_pos rfl,not_not]

theorem carrier (m : Memory) :
    (joined (flatFinish m)).1.2 = mix live := by
  change mix (flatFinish m).1.2 = mix live
  rw [served]

theorem options (m : Memory) (p q : Bool) :
    (∃ z, Executes step (test p q) (joined (flatFinish m)) z) ↔ p ≠ q := by
  rw [support _ 0 (-4) 0 4 (carrier m)]
  cases p <;> cases q <;> decide

theorem successful (p q : Bool) (h : p ≠ q) :
    Executes step (test p q) here (last here p q) ∧
    Executes step (singleTest p) here (first here p) := by
  obtain ⟨z,run⟩ := (options named83 p q).mpr h
  obtain ⟨j,_⟩ := (readIff here p q z).mp run
  exact ⟨(readIff _ _ _ _).mpr ⟨j,rfl⟩,firstRun here p ⟨pos q,allowsFirst p q _ j⟩⟩

end Seeker.Fork240
