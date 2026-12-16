/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_identical_original_word_can_be_executed_twice_for_the_whole_three_key_bill
title: Every demonstrated complete second service still pays exactly the union of the original three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: Every demonstrated complete second service still pays exactly the union of the original three keys. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_pair_writer_separates_the_match_from_the_literal_sparse_output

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

theorem paidTwice (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b f : Bool) :
    Executes stepQO (trial.append trial) (linkedStart b f) (put (links b) (finished b)) ∧
    InClassQO C gTwo (linkedStart b f) ⟨gTwo,trial.append trial⟩ ∧
    satisfies C hr (finished b) ∧ charge (trial.append trial) = keys ∧
    (∀ ε : NNReal, Price086.bill86 ε (trial.append trial) = 3*ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (linkedStart b f) ⟨t,(trial.append trial).append u⟩ ↔
      (∃ v, Executes stepQO u (put (links b) (finished b)) v) ∧
        calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨go,_,_,_,_,_,_,_⟩ := linkedRun C hc hr b f
  obtain ⟨_,back,_,met⟩ := secondService C hc hr b
  have run : Executes stepQO (trial.append trial) (linkedStart b f) (put (links b) (finished b)) := by
    rw [← repeated]
    exact (executes_append stepQO totalWord (writeServe site) _ _).mpr ⟨_,go,back⟩
  have paid : charge (trial.append trial) = keys := by
    rw [charge_append,Finset.union_idempotent,Coupling.cost.2.1]
  refine ⟨run,⟨⟨_,run⟩,?_⟩,met,paid,?_,?_⟩
  · change calibration gTwo (charge (trial.append trial)) ≤ _
    rw [paid,← Coupling.cost.2.1]
    exact (service C hc hr b f).2.1.2
  · intro ε
    change ε * calibration gTwo (charge (trial.append trial)) = _
    rw [paid,← Coupling.cost.2.1,Coupling.cost.2.2,mul_comm]
  · intro t u
    rw [suffix C _ run u,paid]

end

end Seeker.Link217
