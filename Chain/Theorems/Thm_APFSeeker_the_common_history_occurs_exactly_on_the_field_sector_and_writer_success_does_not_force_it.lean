/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_common_history_occurs_exactly_on_the_field_sector_and_writer_success_does_not_force_it
title: Characterization of all live inputs for a common history with an admitted writer and a successful unmatched control
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: Characterization of all live inputs for a common history with an admitted writer and a successful unmatched control. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_writer_executes_with_full_task_and_exact_price_after_the_common_past
import Theorems.Thm_APFSeeker_no_executed_earlier_word_can_create_the_missing_product_condition_on_a_full_input

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem allHistory (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (p : Joint2) (l : light p) :
    (sized p ∧ opposed p ∧ productLaw p) ↔
    ∃ t, Executes step walk (source m p) t ∧ hit walk (source m p) t ∧
      Executes step closeWord t (ready (launch p)) ∧ reaches C hr (launch p) ∧
      InClass C gTwo (source m p) ⟨gTwo,whole⟩ ∧
      history C hr (source m p) whole (ready (launch p)) keys 3 := by
  rw [← axes]
  constructor
  · intro h
    obtain ⟨_,_,_,t,e,_,z⟩ := named245 C hc hr m p h
    exact ⟨t,e,z⟩
  · rintro ⟨t,_,k,_⟩
    exact anyHit _ k p l rfl

/-- All four amplitudes have the right magnitude. The cross terms are live and
opposite. The determinant is eight. Even the designated carrier is recovered. -/
theorem counter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let p : Joint2 := (⟨2,0,2,0⟩,⟨-2,0,2,0⟩)
    let s := source m p
    sized p ∧ opposed p ∧ ¬ productLaw p ∧
    (∀ w t, ¬ hit w s t) ∧ reaches C hr (launch p) ∧
      InClass C gTwo s ⟨gTwo,whole⟩ ∧ history C hr s whole (ready (launch p)) keys 3 := by
  intro p s
  have e : sized p ∧ opposed p ∧ alive p ∧ ¬ productLaw p ∧ light p := by
    simp [p,sized,axisNorm,opposed,alive,productLaw,light,Loader244.bothColumns,SideOpen]
  obtain ⟨_,_,go,same,_⟩ := walkRun s
  exact ⟨e.1,e.2.1,e.2.2.2.1,fun w _ z =>
    e.2.2.2.1 (anyHit w z p e.2.2.2.2 rfl).2.2,
    (completeService C hc hr m p e.2.1 e.2.2.1 go same).2⟩

end Seeker.Past245
