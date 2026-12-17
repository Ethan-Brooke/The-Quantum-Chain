/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_a_single_typed_detector_word_separates_the_matching_reports_and_keeps_its_record
title: The positive test, reread and aligned return run at exactly the fourth address with the original task retained
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: The positive test, reread and aligned return run at exactly the fourth address with the original task retained. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_live_incoming_branch_has_a_zero_counterpart_for_every_sparse_spacing
import Theorems.Thm_APFSeeker_the_new_record_is_read_back_and_the_full_carried_task_survives

set_option autoImplicit false

namespace Seeker.Next218
open Seeker.Link217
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

open APFOne.TurnWriter (pairKey)

theorem follow (x : StQ gTwo) (m : runsQO mark (actQO depart x))
    (r : runsQO listen (actQO mark (actQO depart x))) :
    Executes stepQO witness x (actQO onX (actQO onZ (actQO mark (actQO depart x)))) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨m,rfl⟩,_,⟨r,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem failOn (x : StQ gTwo) (m : ¬ runsQO mark (actQO depart x)) :
    ¬ ∃ v, Executes stepQO witness x v := by
  rintro ⟨_,_,⟨_,rfl⟩,_,⟨ok,_⟩,_⟩
  exact m ok

theorem distinguishes {n : ℕ} (h : 3 ≤ n) :
    Executes stepQO witness (arrival false) lastRoom ∧
    ¬ ∃ v, Executes stepQO witness (offer n) v :=
  ⟨follow _ response posts.1,failOn _ (refuses h)⟩

theorem whole (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    Executes stepQO watched (loaded false) lastRoom ∧
    (InClassQO C gTwo (loaded false) ⟨gTwo,watched⟩ ↔ 4 ≤ cap C gTwo) ∧
    satisfies C hr lastBase ∧ entering.1.1.1 tag = false ∧
    runsQO listen posted ∧ lastRoom.1.1.1 tag = true ∧ fourthKey ∉ keys ∧
    charge watched = insert fourthKey keys ∧ (∀ ε, Price086.bill86 ε watched = 4*ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (loaded false) ⟨t,watched.append u⟩ ↔
      (∃ v, Executes stepQO u lastRoom v) ∧
        calibration gTwo (insert fourthKey keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨lead,_,task,_⟩ := route C hc hr false
  have endRun : Executes stepQO watched (loaded false) lastRoom :=
    (executes_append stepQO totalWord witness _ _).mpr
      ⟨_,lead,(distinguishes (n := 3) (by decide)).1⟩
  obtain ⟨_,bill,value,allPrice⟩ := price
  refine ⟨endRun,?_,remains C hr task,fresh.1,posts.1,posts.2,fresh.2,bill,allPrice,?_⟩
  · constructor
    · intro a
      rw [← value]
      exact a.2
    · intro h
      exact ⟨⟨_,endRun⟩,show calibration gTwo (charge watched) ≤ _ from by rwa [value]⟩
  · intro t u
    exact (suffix C _ endRun u).trans (by rw [bill])

end

end Seeker.Next218
