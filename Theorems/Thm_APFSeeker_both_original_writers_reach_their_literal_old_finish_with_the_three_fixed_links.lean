/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_both_original_writers_reach_their_literal_old_finish_with_the_three_fixed_links
title: Both original launches still reach the original writer and keeper with the complete task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: Both original launches still reach the original writer and keeper with the complete task. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoSensesInOneNativeTenTickFlight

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

theorem atWriter (f : Bool) :
    gainPair false (twiceQ table (Coupling.source f) site site) =
      CornerScalar.joint Derivation.zeroGain TwoWays.singlet := by
  cases f <;> rfl

theorem writerAtTable (f : Bool) :
    runs (writer site) (cutQ table (launch f)) ∧
    act (writer site) (cutQ table (launch f)) = flatWrite named83 := by
  constructor
  · change gainPair false (twiceQ table (Coupling.source f) site site) ≠ zeroJ
    rw [atWriter]
    decide
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change Function.update (fun _ => false) (pairKey site) true =
      (fun r => decide (r = pairKey site))
    funext r
    by_cases e : r = pairKey site
    · subst r; simp
    · simp [e]
  · change onlyAtJ site site (gainPair false (twiceQ table (Coupling.source f) site site)) =
      CornerScalar.field Derivation.zeroGain (onlyAtJ site site TwoWays.singlet)
    rw [atWriter,CornerScalar.localized]

theorem serviceHere (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f : Bool) :
    Executes stepQO trial (put table (launch f)) (put table served) ∧
    InClassQO C gTwo (put table (launch f)) ⟨gTwo,trial⟩ ∧
    WriterBoundary.ServesAt C hr (cutQ table (launch f)) (flatWrite named83) ∧
    satisfies C hr served := by
  obtain ⟨guard,eq⟩ := writerAtTable f
  have ok := (FullLinkedService.service_iff C hc hr (cutQ table (launch f))).mpr guard
  rw [eq] at ok
  have paid : (flatWrite named83).1.1 (pairKey site) = true := by
    change decide (pairKey site = pairKey site) = true
    exact decide_eq_true rfl
  have go : Executes stepQO trial (put table (launch f)) (put table served) :=
    (executes_append stepQO motion (writeServe site) _ _).mpr
      ⟨_,Coupling.motionRun table (launch f),_,⟨guard,congrArg (put table) eq.symm⟩,
        _,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨go,⟨⟨_,go⟩,?_⟩,ok,ok.2.2.2.2.2.1⟩
  change calibration gTwo (charge trial) ≤ _
  rw [Coupling.cost.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end

end Seeker.Join219
