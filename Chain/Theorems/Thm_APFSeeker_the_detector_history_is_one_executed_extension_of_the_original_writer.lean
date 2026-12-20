/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_detector_history_is_one_executed_extension_of_the_original_writer
title: The common linked detector extends the served trial by one fresh paid address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The common linked detector extends the served trial by one fresh paid address. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_paid_detector_reads_the_reachable_link_on_either_held_knock
import Theorems.Thm_APFSeeker_the_echo_link_is_outside_the_served_sector_at_every_later_budget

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

private theorem price (C : NNReal) (w : Word Fr gTwo gTwo) {x z : StQ gTwo}
    (e : Executes stepQO w x z) (p : charge w = paid) :
    (∀ ε, bill86 ε w = 4 * ε) ∧ (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t), InClassQO C gTwo x ⟨t,w.append v⟩ ↔
      (∃ y, Executes stepQO v z y) ∧ calibration gTwo (paid ∪ charge v) ≤ cap C gTwo := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [p,cost.2.2,mul_comm]
  · change ((∃ y, Executes stepQO w x y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [p,cost.2.2,and_iff_right ⟨_,e⟩]
  · intro t v
    rw [Trial142.suffix C w e v,p]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (a : Bool) :
    let x := liftRoom (table a) (start site b named83)
    let s := arrive a k
    let z := finish a k
    HeldGrid138.OriginalRun C hr b k ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO (runTo k) x s ∧ InClassQO C gTwo x ⟨gTwo,runTo k⟩ ∧
    Return.satisfies C hr (s.1.1,s.2) ∧ charge (runTo k) = keys ∧ s.1.1.1 bit = false ∧
    (∀ y, Executes stepQO (readAt k) x y ↔ a = true ∧ y = z) ∧
    (InClassQO C gTwo x ⟨gTwo,readAt k⟩ ↔ a = true ∧ 4 ≤ cap C gTwo) ∧
    (a = true → Executes stepQO (readAt k) x z ∧ z.1.1.1 bit = true ∧
      Executes stepQO (Word.single rd) z z ∧ Return.satisfies C hr (z.1.1,z.2) ∧
      charge (readAt k) = paid ∧ (∀ ε, bill86 ε (readAt k) = 4 * ε) ∧
      (InClassQO C gTwo x ⟨gTwo,readAt k⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∀ {t : Ctx} (v : Word Fr gTwo t), InClassQO C gTwo x ⟨t,(readAt k).append v⟩ ↔
        (∃ y, Executes stepQO v z y) ∧ calibration gTwo (paid ∪ charge v) ≤ cap C gTwo) := by
  intro x s z
  obtain ⟨service,all⟩ := TrialField140.named C hc hr b k
  obtain ⟨run,ad,_⟩ := all (table a)
  obtain ⟨ok,old⟩ := originalData C hr b k service
  obtain ⟨three,four⟩ := charges k old
  have ex : Executes stepQO (runTo k) x s :=
    (executes_append stepQO (Knock132.wholeWord k) (flight 6) x _).mpr
      ⟨liftRoom (table a) (served k),run,Trial142.flightRun 6 _⟩
  have before : InClassQO C gTwo x ⟨gTwo,runTo k⟩ := by
    have fit := ad.2
    change calibration gTwo (charge (Knock132.wholeWord k)) ≤ _ at fit
    rw [old] at fit
    exact ⟨⟨_,ex⟩,show calibration gTwo (charge (runTo k)) ≤ _ by rw [three]; exact fit⟩
  have keep := carriedBook 6 (table a) (served k)
  have data := saved C hr (served k) s ok keep.1 keep.2
  have iffRun := appendCheck a k ex
  refine ⟨service,ad,ex,before,data.2.2.1,three,(congrFun keep.1 bit).trans (blank k),
    iffRun,?_,?_⟩
  · change ((∃ y, Executes stepQO (readAt k) x y) ∧ calibration gTwo (charge (readAt k)) ≤ _) ↔ _
    rw [four,cost.2.2]
    exact and_congr ⟨fun ⟨y,h⟩ => ((iffRun y).mp h).1,
      fun h => ⟨z,(iffRun z).mpr ⟨h,rfl⟩⟩⟩ Iff.rfl
  · intro h
    have e := (iffRun z).mpr ⟨h,rfl⟩
    exact ⟨e,data.1,data.2.1,data.2.2.2,four,price C _ e four⟩

end Seeker.Link226
