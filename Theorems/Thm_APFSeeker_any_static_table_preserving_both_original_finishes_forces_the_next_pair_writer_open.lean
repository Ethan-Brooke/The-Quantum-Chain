/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_any_static_table_preserving_both_original_finishes_forces_the_next_pair_writer_open
title: No choice of static links can give the sparse writer answer after both exact original finishes and the same flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: No choice of static links can give the sparse writer answer after both exact original finishes and the same flight. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_linked_tick_preserves_the_relation_between_both_launches_and_the_served_field
import Theorems.Thm_APFSeeker_the_two_mode_match_and_the_operational_failure_on_the_original_b06_trial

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

theorem extract (L : LinksQ) (x : Room) (z : StQ gTwo)
    (h : Executes stepQO (writeServe site) (put L x) z) :
    gainPair false (x.1.2 site site) = z.1.1.2 site site := by
  obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,fin⟩ := h
  exact congrArg (fun w : StQ gTwo => w.1.1.2 site site) fin

theorem actualValue (L : LinksQ) (f : Bool)
    (h : Executes stepQO trial (put L (launch f)) (put L served)) :
    returnValue L (Coupling.source f) = origin := by
  obtain ⟨z,run,s⟩ := (executes_append stepQO motion (writeServe site) _ _).mp h
  have e := uniqueEnd motion run (Coupling.motionRun L (launch f))
  subst z
  have sh : served.1.2 site site = origin := by rw [ground]; rfl
  exact (extract L _ _ s).trans sh

theorem forced (L : LinksQ)
    (h : ∀ f : Bool, Executes stepQO trial (put L (launch f)) (put L served)) :
    returnValue L served.1.2 = CornerScalar.joint (0,-4) origin ∧
    runsQO (writer site) (put L (cutQ L served)) := by
  have e : returnValue L served.1.2 = bothRows origin origin :=
    (law L).trans (congrArg₂ bothRows (actualValue L false (h false)) (actualValue L true (h true)))
  refine ⟨e,?_⟩
  change returnValue L served.1.2 ≠ zeroJ
  exact fun z => (by decide : bothRows origin origin ≠ zeroJ) (e.symm.trans z)

theorem obstruction (L : LinksQ)
    (h : ∀ f : Bool, Executes stepQO trial (put L (launch f)) (put L served))
    (f : Bool) {z : StQ gTwo} (e : Executes stepQO totalWord (put L (launch f)) z)
    (n : ℕ) :
    runsQO (writer site) z ∧
    ¬ runsQO (writer site) (put L (Dispatch.shiftGrid (cutQ L served)
      (placedKnock (cube n) (endpoint 2).1.2))) := by
  have expected : Executes stepQO totalWord (put L (launch f)) (put L (cutQ L served)) :=
    (executes_append stepQO trial motion _ _).mpr ⟨_,h f,Coupling.motionRun L served⟩
  rw [uniqueEnd _ e expected]
  refine ⟨(forced L h).2,?_⟩
  change ¬ gainPair false (placedKnock (cube n) (endpoint 2).1.2 site site) ≠ zeroJ
  apply not_not.mpr
  change gainPair false (placedKnock (cube n) (fly (fly served.1.2)) site site) = zeroJ
  rw [ground,placedKnock,if_pos (by simp [cube,site]),Profile210.twoAtHome]
  rfl

end

end Seeker.Link217
