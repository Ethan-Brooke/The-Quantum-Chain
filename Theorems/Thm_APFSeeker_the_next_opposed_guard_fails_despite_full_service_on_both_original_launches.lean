/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_next_opposed_guard_fails_despite_full_service_on_both_original_launches
title: Original service and six more ticks leave home empty on both launches for the same three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: Original service and six more ticks leave home empty on both launches for the same three keys. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_opposed_writer_keeps_one_live_row_for_each_original_launch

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

theorem homeVacant (f : Bool) : (dest f).1.2 site site = zeroJ := by
  change twiceQ net (onlyAtJ site site (seed f)) site site = _
  cases f <;> rfl

theorem changed (f : Bool) : ready f ≠ served := by
  intro e
  have eq := congrArg (fun y : Room => y.1.2 site site) e
  change onlyAtJ site site (seed f) site site = served.1.2 site site at eq
  rw [ground] at eq
  cases f <;> revert eq <;> decide

theorem route (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f : Bool) :
    Executes stepQO totalWord (loaded f) (arrival f) ∧
    InClassQO C gTwo (loaded f) ⟨gTwo,totalWord⟩ ∧
    satisfies C hr (dest f) ∧ (dest f).1.1 = served.1.1 ∧
    (dest f).2 = served.2 ∧ charge totalWord = keys ∧
    (∀ ε : NNReal, Price086.bill86 ε totalWord = 3*ε) ∧
    ¬ runsQO (writer site) (arrival f) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (loaded f) ⟨t,totalWord.append u⟩ ↔
      (∃ v, Executes stepQO u (arrival f) v) ∧
        calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨go,ad,_,met⟩ := prepare C hc hr f
  have run : Executes stepQO totalWord (loaded f) (arrival f) :=
    (executes_append stepQO trial motion _ _).mpr ⟨_,go,Coupling.motionRun net (ready f)⟩
  have paid : charge totalWord = keys := by
    rw [totalWord,charge_append,Coupling.cost.1,Finset.union_empty,Coupling.cost.2.1]
  refine ⟨run,⟨⟨_,run⟩,?_⟩,preservesTask C hr (x := ready f) rfl rfl met,rfl,rfl,paid,?_,?_,?_⟩
  · change calibration gTwo (charge totalWord) ≤ _
    rw [paid,← Coupling.cost.2.1]
    exact ad.2
  · intro ε
    change ε * calibration gTwo (charge totalWord) = _
    rw [paid,← Coupling.cost.2.1,Coupling.cost.2.2,mul_comm]
  · change ¬ gainPair false ((dest f).1.2 site site) ≠ zeroJ
    rw [homeVacant]
    exact not_not.mpr rfl
  · intro t u
    rw [suffix C _ run u,paid]

end

end Seeker.Next218
