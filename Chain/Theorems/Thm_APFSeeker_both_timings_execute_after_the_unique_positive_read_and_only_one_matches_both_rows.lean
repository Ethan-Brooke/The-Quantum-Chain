/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_both_timings_execute_after_the_unique_positive_read_and_only_one_matches_both_rows
title: The same successful read can precede either full service and exactly one of them matches both rows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: The same successful read can precede either full service and exactly one of them matches both rows. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_writer_and_full_history_survive_at_both_times_from_one_captured_room

set_option autoImplicit false

namespace Seeker.Start256

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255

theorem onMarks (d e : D) :
    savedBit (canonical97 d e) = (d.1 == e.1) :=
  Timing247.canonicalTag _ _ _

theorem onlyRead (m : Memory) (b : Bool) :
    Executes step (watch b) (captured (src m)) (captured (src m)) ↔ savedBit m = b := by
  rw [watchAt,savedAtSource,and_iff_left rfl]

theorem timed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    admitted C (src m) (trial b b) ↔ high (atTime b (src m)) :=
  (admitIff C hc hr m b b).trans (bothCuts C hc hr m b).2.2.symm

theorem alternatives (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    let x := src m
    let y := captured x
    Executes step onset x y ∧
    (Executes step (watch b) y y ↔ savedBit m = b) ∧
    (∀ i, admitted C x (trial b i) ↔ savedBit m = b) ∧
    (∀ i, receipt C hr m i (trial b i) ↔ savedBit m = b) ∧
    (∀ i, receipt C hr m i (plain i)) ∧
    (∀ i, high (atTime i x) ↔ savedBit m = i) := by
  exact ⟨(enter _).1,onlyRead m b,admitIff C hc hr m b,runIf C hc hr m b,
    plainReceipt C hc hr m,fun i => (bothCuts C hc hr m i).2.2⟩

theorem named256 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := src m
    let b := savedBit m
    let y := captured x
    Executes step onset x y ∧ Executes step (watch b) y y ∧
    (¬ ∃ z, Executes step (watch (!b)) y z) ∧
    receipt C hr m b (trial b b) ∧ high (atTime b x) ∧
    receipt C hr m (!b) (trial b (!b)) ∧ ¬ high (atTime (!b) x) ∧
    (∀ i, ¬ admitted C x (trial (!b) i)) ∧
    ∀ i, receipt C hr m i (plain i) := by
  intro x b y
  have ne : savedBit m ≠ (!b) := (show ∀ v : Bool, v ≠ (!v) by decide) b
  refine ⟨(enter x).1,(onlyRead m b).mpr rfl,?_,(runIf C hc hr m b b).mpr rfl,
    (bothCuts C hc hr m b).2.2.mpr rfl,(runIf C hc hr m b (!b)).mpr rfl,
    fun h => ne ((bothCuts C hc hr m (!b)).2.2.mp h),
    fun i h => ne ((admitIff C hc hr m (!b) i).mp h),plainReceipt C hc hr m⟩
  rintro ⟨z,h⟩
  exact ne ((savedAtSource m).symm.trans ((watchAt x z (!b)).mp h).1)

end Seeker.Start256
