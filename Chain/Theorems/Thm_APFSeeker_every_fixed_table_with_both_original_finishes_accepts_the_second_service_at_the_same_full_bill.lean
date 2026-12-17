/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_every_fixed_table_with_both_original_finishes_accepts_the_second_service_at_the_same_full_bill
title: The static obstruction is an actual in budget continuation with the whole family at both finishes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The static obstruction is an actual in budget continuation with the whole family at both finishes. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_any_static_table_preserving_both_original_finishes_forces_the_next_pair_writer_open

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

open APFOne.TurnWriter (pairKey)

theorem staticTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (L : LinksQ)
    (h : ∀ a : Bool, Executes stepQO trial (put L (launch a)) (put L served))
    (f : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr f 0 ∧ Complete C hr f trial served ∧
    InClassQO C gTwo (put L (launch f)) ⟨gTwo,trial⟩ ∧
    Executes stepQO totalWord (put L (launch f)) (put L (cutQ L served)) ∧
    runsQO (writer site) (put L (cutQ L served)) ∧
    ¬ runsQO (writer site) (put L (Dispatch.shiftGrid (cutQ L served)
      (placedKnock (cube n) (endpoint 2).1.2))) ∧
    ∃ y : Room, satisfies C hr y ∧
      Executes stepQO (trial.append trial) (put L (launch f)) (put L y) ∧
      InClassQO C gTwo (put L (launch f)) ⟨gTwo,trial.append trial⟩ ∧
      charge (trial.append trial) = keys ∧
      (∀ ε : NNReal, Price086.bill86 ε (trial.append trial) = 3*ε) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClassQO C gTwo (put L (launch f)) ⟨t,(trial.append trial).append u⟩ ↔
        (∃ v, Executes stepQO u (put L y) v) ∧
          calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨old,prior,_⟩ := named215 C hc hr f
  let x := cutQ L served
  let z := act (writer site) x
  let y := ServingMotion.finish z
  have go : Executes stepQO totalWord (put L (launch f)) (put L x) :=
    (executes_append stepQO trial motion _ _).mpr ⟨_,h f,Coupling.motionRun L served⟩
  obtain ⟨ok,no⟩ := obstruction L h f go n
  have met := (FullLinkedService.service_iff C hc hr x).mpr ok
  have paid : z.1.1 (pairKey site) = true := by
    change Function.update x.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have back : Executes stepQO (writeServe site) (put L x) (put L y) :=
    ⟨put L z,⟨ok,rfl⟩,_,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have run : Executes stepQO (trial.append trial) (put L (launch f)) (put L y) :=
    (executes_append stepQO totalWord (writeServe site) _ _).mpr ⟨_,go,back⟩
  have allPaid : charge (trial.append trial) = keys := by
    rw [charge_append,Finset.union_idempotent,Coupling.cost.2.1]
  refine ⟨old,prior,⟨⟨_,h f⟩,prior.2.1.2⟩,go,ok,no,y,met.2.2.2.2.2.1,run,
    ⟨⟨_,run⟩,?_⟩,allPaid,?_,?_⟩
  · change calibration gTwo (charge (trial.append trial)) ≤ _
    rw [allPaid,← Coupling.cost.2.1]
    exact prior.2.1.2
  · intro ε
    change ε * calibration gTwo (charge (trial.append trial)) = _
    rw [allPaid,← Coupling.cost.2.1,Coupling.cost.2.2,mul_comm]
  · intro t u
    rw [suffix C _ run u,allPaid]

end

end Seeker.Link217
