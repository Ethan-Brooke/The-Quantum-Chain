/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_one_original_trial_realizes_both_coefficients_while_a_changed_ring_setting_breaks_the_identification
title: The actual two contributions fix one nonnegative calibration on a full trial but the field survives removal of the knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: The actual two contributions fix one nonnegative calibration on a full trial but the field survives removal of the knocks. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_complete_original_runs_through_the_two_knocks_the_meeting_and_the_hub_have_exact_union_bills
import Theorems.Thm_APFSeeker_the_actual_unscaled_return_agrees_with_a_unitary_Dirac_round_up_to_one_exact_gain
import Theorems.Thm_APFSeeker_no_common_executed_word_reads_the_two_held_settings_as_one_Dirac_rule_through_the_grid_and_book
import Theorems.Thm_APFSeeker_the_positive_coefficients_and_the_two_source_phases_are_uniquely_recovered_from_the_four_readings

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem uniquePositive (a : Pair) (b : Option Bool) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    square (struck a (finishAt (near b))).1.2 =
      (c : ℂ) • (free freq *ᵥ hands (prepared a (arrival b))) +
      (d : ℂ) • hands (struck a (arrival b)) ↔
    a = (1,2) ∧ c = 64 ∧ d = (near b : ℝ) := by
  have e := (fit b 64 (near b)).mpr ⟨rfl,rfl⟩
  rw [directions] at e
  change square (finishAt (near b)).1.2 = _ at e
  change square (finishAt (near b)).1.2 = _ ↔ _
  rw [e]
  have h : 0 < (near b : ℝ) := by cases b <;> norm_num [near]
  simpa only [Complex.ofReal_ofNat,Complex.ofReal_intCast] using
    classify (arrival b) a c d 64 (near b) hc hd (by norm_num) h

theorem removed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (a : Pair)
    (b : Option Bool) :
    charged C s (collect b) (finishAt (near b)) throughKeys 8 ∧
    (finishAt (near b)).1 = (struck a (finishAt (near b))).1 ∧
    (∀ p, src p → servedAt C hr p (finishAt (near b))) ∧
    ((∃ y, Executes step detect (finishAt (near b)) y) ↔ b = none) := by
  obtain ⟨_,c,_⟩ := exactOriginal C hc hr s
  refine ⟨account C s _ _ _ _ (fullRun b c.1) (throughCost b).1
    (by simpa using (throughCost b).2),rfl,allTasks C hr _,?_⟩
  constructor
  · rintro ⟨_,_,⟨h,_⟩,_⟩
    exact (signalIff b).mp h
  · rintro rfl
    exact ⟨_,onHub⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool)
    (a : Pair) :
    let x := arrival b
    let u := prepared a x
    let v := struck a x
    let z := struck a (finishAt (near b))
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    charged C s (Fixed204.whole b) x sevenKeys 7 ∧
    Executes step (word (loadPair a)) x u ∧ paired u a ∧
    Executes step (nativeWord 0) u (after 0 u) ∧ Executes step (nativeWord 1) (after 0 u) v ∧
    paired v (a.1+1,a.2+1) ∧ hands v = (-Complex.I) • (betaM *ᵥ hands u) ∧
    charged C s (stage a b) v sevenKeys 7 ∧
    Executes step combine v z ∧ charged C s (flight a b) z throughKeys 8 ∧
    ((∃ y, Executes step (tested a b) (launch s) y) ↔ b = none) ∧
    (b = none → z.1.1 outKey = false ∧ (struck a registered).1.1 outKey = true ∧
      Executes step detect z (struck a registered) ∧
      charged C s (tested a b) (struck a registered) detectedKeys 9) ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p x ∧ servedAt C hr p u ∧ servedAt C hr p (after 0 u) ∧
      servedAt C hr p v ∧ servedAt C hr p z ∧
      (b = none → servedAt C hr p (struck a registered))) ∧
    (∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      (square z.1.2 = (c : ℂ) • (free freq *ᵥ hands u) + (d : ℂ) • hands v ↔
        a = (1,2) ∧ c = 64 ∧ d = (near b : ℝ))) ∧
    (finishAt (near b)).1 = z.1 := by
  obtain ⟨r,j,k,l,m,n,o⟩ := allBills C hc hr s a b
  obtain ⟨e,f,g,_,_,_,pairedOut⟩ := intervenes a (arrival b)
  refine ⟨r,j,k,e,(setPair _ _).1,f,g,pairedOut,join _ _ (setPair _ _).1,l,gather a b,m,n,
    ?_,?_,uniquePositive a b,rfl⟩
  · rintro h
    subst b
    exact ⟨outBefore _,outAfter,sense a,o rfl⟩
  · intro p h
    obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,r₇⟩ := atEveryCut C hr a b p h
    exact ⟨r₁,r₂,r₃,r₄,r₅,r₆,fun _ => r₇⟩

end Seeker.Mass207
