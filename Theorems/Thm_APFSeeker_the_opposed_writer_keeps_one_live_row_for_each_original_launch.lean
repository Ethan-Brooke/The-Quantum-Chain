/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_opposed_writer_keeps_one_live_row_for_each_original_launch
title: Both original launches serve the complete family with different written fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: Both original launches serve the complete family with different written fields. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_EightFixedLinksAndTheTwoOriginalLaunches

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

theorem acquired (f : Bool) :
    gainPair false (twiceQ net (Coupling.source f) site site) = seed f := by
  cases f <;> rfl

theorem prepare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f : Bool) :
    Executes stepQO trial (loaded f) (put net (ready f)) ∧
    InClassQO C gTwo (loaded f) ⟨gTwo,trial⟩ ∧
    WriterBoundary.ServesAt C hr (firstCut f) (written f) ∧ satisfies C hr (ready f) := by
  have guard : runs (writer site) (firstCut f) := by
    change gainPair false (twiceQ net (Coupling.source f) site site) ≠ zeroJ
    rw [acquired]
    cases f <;> decide
  have eq : act (writer site) (firstCut f) = written f := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Function.update (fun _ => false) (pairKey site) true =
        (fun r => decide (r = pairKey site))
      funext r
      by_cases e : r = pairKey site
      · subst r; simp
      · simp [e]
    · exact congrArg (onlyAtJ site site) (acquired f)
  have ok := (FullLinkedService.service_iff C hc hr (firstCut f)).mpr guard
  rw [eq] at ok
  have paid : (written f).1.1 (pairKey site) = true := decide_eq_true (rfl : pairKey site = _)
  have go : Executes stepQO trial (loaded f) (put net (ready f)) :=
    (executes_append stepQO motion (writeServe site) _ _).mpr
      ⟨_,Coupling.motionRun net (launch f),_,⟨guard,congrArg (put net) eq.symm⟩,
        _,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨go,⟨⟨_,go⟩,?_⟩,ok,ok.2.2.2.2.2.1⟩
  change calibration gTwo (charge trial) ≤ _
  rw [Coupling.cost.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end

end Seeker.Next218
