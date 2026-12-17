/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_one_admitted_three_key_flight_reaches_both_counted_places_and_completes_the_task
title: One actual cut in the unchanged served flight and both guards for every later word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: One actual cut in the unchanged served flight and both guards for every later word. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_original_writers_reach_their_literal_old_finish_with_the_three_fixed_links
import Definitions.Def_APFSeeker_TheCommonArrivalAndTheTwoSerialReceiverTests

set_option autoImplicit false

namespace Seeker.Join219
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

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

theorem traverse (L : LinksQ) (x : Room) :
    let y : StQ atY := put L (Dispatch.shiftGrid x
      (tickSecondThrough 1 (L 1) (passage L x.1.2)))
    Executes stepQO firstFour (put L x) y ∧
    Executes stepQO nextTwo y (put L (cutQ L x)) := by
  exact ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩⟩

theorem sameCut (f : Bool) (run : Executes stepQO trial (start f) (put table served)) :
    Executes stepQO stem (start f) ten ∧ Executes stepQO nextTwo ten (put table finish) := by
  have eq : ten = put table (Dispatch.shiftGrid served
      (tickSecondThrough 1 (table 1) (passage table (twiceQ table served.1.2)))) := by
    exact congrArg (fun F => put table (Dispatch.shiftGrid served
      (tickSecondThrough 1 (table 1) (passage table (twiceQ table F))))) ground.symm
  have h := traverse table (cutQ table served)
  rw [eq]
  exact ⟨(executes_append stepQO (trial.append motion) firstFour _ _).mpr
    ⟨_,(executes_append stepQO trial motion _ _).mpr
      ⟨_,run,Coupling.motionRun table served⟩,h.1⟩,h.2⟩

theorem paid : charge stem = keys ∧ charge free = keys := by
  have h := Relay211.cut served
  have a : charge stem = keys := by
    rw [stem,charge_append,charge_append,Coupling.cost.1,h.2.2.2.1,
      Finset.union_empty,Finset.union_empty,Coupling.cost.2.1]
  exact ⟨a,by rw [free,charge_append,h.2.2.2.2,Finset.union_empty,a]⟩

theorem through (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f : Bool) :
    Executes stepQO stem (start f) ten ∧ InClassQO C gTwo (start f) ⟨atY,stem⟩ ∧
    Executes stepQO nextTwo ten (put table finish) ∧
    Executes stepQO free (start f) (put table finish) ∧
    InClassQO C gTwo (start f) ⟨gTwo,free⟩ ∧ satisfies C hr finish ∧
    charge free = keys ∧ (∀ ε : NNReal, Price086.bill86 ε free = 3*ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (start f) ⟨t,free.append u⟩ ↔
      (∃ v, Executes stepQO u (put table finish) v) ∧
      calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨go,ad,_,met⟩ := serviceHere C hc hr f
  obtain ⟨p,q⟩ := sameCut f go
  have r := (executes_append stepQO stem nextTwo (start f) (put table finish)).mpr ⟨_,p,q⟩
  refine ⟨p,⟨⟨_,p⟩,?_⟩,q,r,⟨⟨_,r⟩,?_⟩,preservesTask C hr (x:=served) rfl rfl met,
    paid.2,?_,?_⟩
  · change calibration gTwo (charge stem) ≤ _
    rw [paid.1,← Coupling.cost.2.1]
    exact ad.2
  · change calibration gTwo (charge free) ≤ _
    rw [paid.2,← Coupling.cost.2.1]
    exact ad.2
  · intro ε
    change ε * calibration gTwo (charge free) = _
    rw [paid.2,← Coupling.cost.2.1,Coupling.cost.2.2,mul_comm]
  · intro t u
    rw [suffix C free r u,paid.2]

end

end Seeker.Join219
