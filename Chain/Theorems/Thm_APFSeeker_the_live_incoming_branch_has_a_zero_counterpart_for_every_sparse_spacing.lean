/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_live_incoming_branch_has_a_zero_counterpart_for_every_sparse_spacing
title: A live forward ray at the next tick disappears on the sparse substitution for every spacing at least three
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: A live forward ray at the next tick disappears on the sparse substitution for every spacing at least three. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneFurtherStepAndAReceiverAwayFromHome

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

theorem response : runsQO mark entering := by
  change TwoWaysGrid.openSecondAt watch true (tickSecondThrough 1 (net 1) (dest false).1.2)
  refine ⟨site,Or.inl (Or.inr ?_)⟩
  have v : (tickSecondThrough 1 (net 1) (dest false).1.2 site watch).1.x = 8 := rfl
  rw [v]
  decide

theorem sameAway {n : ℕ} (h : 3 ≤ n) (p : V3) :
    placedKnock (cube n) (endpoint 2).1.2 p incoming =
      fly (fly impulse) p incoming := by
  have t : see (placedKnock (cube n) (endpoint 2).1.2) p incoming = flight 2 p incoming := by
    by_cases u : p = site
    · subst p
      exact cubeOff h (by decide) _ (by decide)
    rw [maskStays _ _ _ _ u,heldHere _ _ _ u]
  change see _ _ _ = see (fly (fly served.1.2)) p incoming at t
  rw [ground] at t
  exact Prod.ext (faceInj (congrArg Prod.fst t)) (faceInj (congrArg Prod.snd t))

theorem refuses {n : ℕ} (h : 3 ≤ n) : ¬ runsQO mark (actQO depart (offer n)) := by
  change ¬ TwoWaysGrid.openSecondAt watch true
    (tickSecondThrough 1 (net 1) (placedKnock (cube n) (endpoint 2).1.2))
  rintro ⟨p,hp⟩
  have e : behind 1 watch = incoming := rfl
  simp only [TwoWays.secondOpen,MarkWorld.SideOpen,tickSecondThrough,tickThrough,
    trueFrom,e,sameAway h] at hp
  by_cases a : p = site
  · subst p
    have data : fly (fly impulse) site incoming = (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩) := by rfl
    rw [data] at hp
    revert hp; decide
  have off : fly (fly impulse) p incoming = zeroJ := by
    have t := heldHere 2 p incoming a
    change see (fly (fly served.1.2)) p incoming = 0 at t
    rw [ground] at t
    exact Prod.ext (faceInj ((congrArg Prod.fst t).trans (by norm_num [zeroJ,toC]; rfl)))
      (faceInj ((congrArg Prod.snd t).trans (by norm_num [zeroJ,toC]; rfl)))
  rw [off] at hp
  revert hp; decide

end

end Seeker.Next218
