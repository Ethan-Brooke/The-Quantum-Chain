/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_full_linked_run_pays_the_same_three_addresses_and_preserves_all_carried_tasks
title: The projected served task and both future guards on the same fixed link history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The projected served task and both future guards on the same fixed link history. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_fixed_three_edges_leave_the_entire_original_writer_and_keeper_intact

set_option autoImplicit false

namespace Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

theorem uniqueEnd {g h : Ctx} (v : Word Fr g h) {x : StQ g} {y z : StQ h}
    (left : Executes stepQO v x y) (right : Executes stepQO v x z) : y = z := by
  induction v with
  | nil => exact left.symm.trans right
  | cons f v ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := left
    obtain ⟨_,⟨_,rfl⟩,right⟩ := right
    exact ih left right

theorem suffix (C : NNReal) (w : Word Fr gTwo gTwo) {x y : StQ gTwo}
    (run : Executes stepQO w x y) {h : Ctx} (u : Word Fr gTwo h) :
    InClassQO C gTwo x ⟨h,w.append u⟩ ↔
    (∃ t, Executes stepQO u y t) ∧ calibration gTwo (charge w ∪ charge u) ≤ cap C gTwo := by
  constructor
  · rintro ⟨⟨v,both⟩,budget⟩
    obtain ⟨m,hm,ht⟩ := (executes_append stepQO w u x v).mp both
    have e := uniqueEnd w hm run
    subst m
    change calibration gTwo (charge (w.append u)) ≤ cap C gTwo at budget
    exact ⟨⟨v,ht⟩,by simpa only [charge_append] using budget⟩
  · rintro ⟨⟨v,tail⟩,budget⟩
    refine ⟨⟨v,(executes_append stepQO w u x v).mpr ⟨y,run,tail⟩⟩,?_⟩
    change calibration gTwo (charge (w.append u)) ≤ cap C gTwo
    rwa [charge_append]

theorem linkedRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b f : Bool) :
    Executes stepQO totalWord (linkedStart b f) (linkedEnd b) ∧
    InClassQO C gTwo (linkedStart b f) ⟨gTwo,totalWord⟩ ∧
    satisfies C hr (unwrapped b) ∧ (unwrapped b).1.1 = served.1.1 ∧
    (unwrapped b).2 = served.2 ∧ charge totalWord = keys ∧
    (∀ ε : NNReal, Price086.bill86 ε totalWord = 3*ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (linkedStart b f) ⟨t,totalWord.append u⟩ ↔
      (∃ v, Executes stepQO u (linkedEnd b) v) ∧
        calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨go,ad,_,met⟩ := service C hc hr b f
  have run : Executes stepQO totalWord (linkedStart b f) (linkedEnd b) :=
    (executes_append stepQO trial motion _ _).mpr ⟨_,go,Coupling.motionRun (links b) served⟩
  have paid : charge totalWord = keys := by
    rw [totalWord,charge_append,Coupling.cost.1,Finset.union_empty,Coupling.cost.2.1]
  refine ⟨run,⟨⟨_,run⟩,?_⟩,preservesTask C hr (x := served) rfl rfl met,rfl,rfl,paid,?_,?_⟩
  · change calibration gTwo (charge totalWord) ≤ _
    rw [paid,← Coupling.cost.2.1]
    exact ad.2
  · intro ε
    change ε * calibration gTwo (charge totalWord) = _
    rw [paid,← Coupling.cost.2.1,Coupling.cost.2.2,mul_comm]
  · intro t u
    rw [suffix C _ run u,paid]

end

end Seeker.Link217
