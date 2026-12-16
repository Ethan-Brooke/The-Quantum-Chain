/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_two_mode_match_and_the_operational_failure_on_the_original_b06_trial
title: The moving mirror pair agrees exactly while a second execution of the original writer distinguishes the two fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The moving mirror pair agrees exactly while a second execution of the original writer distinguishes the two fields. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_changing_the_flat_input_before_the_writer_still_cannot_give_the_sparse_pair
import Theorems.Thm_APFSeeker_the_identical_original_word_can_be_executed_twice_for_the_whole_three_key_bill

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

theorem named217 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f : Bool)
    {L : ℕ} (h : 3 ≤ L) :
    HeldGrid138.OriginalRun C hr f 0 ∧ Complete C hr f trial served ∧
    Executes stepQO trial (linkedStart true f) (put (links true) served) ∧
    InClassQO C gTwo (linkedStart true f) ⟨gTwo,trial⟩ ∧
    WriterBoundary.ServesAt C hr (cutQ (links true) (launch f)) (flatWrite named83) ∧
    Executes stepQO totalWord (linkedStart true f) (linkedEnd true) ∧
    InClassQO C gTwo (linkedStart true f) ⟨gTwo,totalWord⟩ ∧
    satisfies C hr (unwrapped true) ∧ charge totalWord = keys ∧
    (∀ ε : NNReal, Price086.bill86 ε totalWord = 3*ε) ∧
    reportAt (packet true) id mode = reportAt (sparse L) id mode ∧
    (reading (0,0,0) (packet true)).2 - (reading (0,0,0) (sparse L)).2 = -48 ∧
    runsQO (writer site) (linkedEnd true) ∧ ¬ runsQO (writer site) (offered true L) ∧
    Executes stepQO (trial.append trial) (linkedStart true f) (put (links true) (finished true)) ∧
    InClassQO C gTwo (linkedStart true f) ⟨gTwo,trial.append trial⟩ ∧
    satisfies C hr (finished true) ∧ charge (trial.append trial) = keys ∧
    (∀ ε : NNReal, Price086.bill86 ε (trial.append trial) = 3*ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (linkedStart true f) ⟨t,(trial.append trial).append u⟩ ↔
      (∃ v, Executes stepQO u (put (links true) (finished true)) v) ∧
        calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨original,prior,_⟩ := named215 C hc hr f
  obtain ⟨go,ad,writerOK,_⟩ := service C hc hr true f
  obtain ⟨run,paid,met,_,_,keysOK,bill,_⟩ := linkedRun C hc hr true f
  exact ⟨original,prior,go,ad,writerOK,run,paid,met,keysOK,bill,(fitsPair h).1,
    missesRest true h,(secondService C hc hr true).1,blocks true L,paidTwice C hc hr true f⟩

end

end Seeker.Link217
