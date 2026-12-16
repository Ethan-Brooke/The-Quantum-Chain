/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_four_components_are_zero_on_the_literal_exchange_at_every_allowed_spacing
title: A common scalar cannot hide four zero components of the proposed exchange
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: A common scalar cannot hide four zero components of the proposed exchange. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourOutputWeightsInTheOriginalOpposedExperiment

import Definitions.Def_APFSeeker_TheNineCorrectionsToTheMovingRow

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

theorem outsideHome {n : ℕ} (h : 3 ≤ n) (q : V3) (e : q ≠ site) :
    sparse n q = toC (flatAt q) :=
  (congrArg Prod.fst (cubeOff h (n := 2) (by decide) q e)).trans (atPoint true q).2

theorem fourZeros {n : ℕ} (h : 3 ≤ n) :
    (sparse n ⟨2,0,2⟩).1 = 0 ∧ (sparse n ⟨0,0,2⟩).2 = 0 ∧
    (sparse n ⟨2,0,0⟩).1 = 0 ∧ (sparse n site).2 = 0 := by
  have a : (flatAt ⟨2,0,2⟩).r = 0 ∧ (flatAt ⟨2,0,2⟩).x = 0 := ⟨rfl,rfl⟩
  have b : (flatAt ⟨0,0,2⟩).y = 0 ∧ (flatAt ⟨0,0,2⟩).z = 0 := ⟨rfl,rfl⟩
  have c : (flatAt ⟨2,0,0⟩).r = 0 ∧ (flatAt ⟨2,0,0⟩).x = 0 := ⟨rfl,rfl⟩
  rw [outsideHome h ⟨2,0,2⟩ (by decide),outsideHome h ⟨0,0,2⟩ (by decide),
    outsideHome h ⟨2,0,0⟩ (by decide),show sparse n site = (-16*I,0) from
      congrArg Prod.fst (hit n)]
  simp [toC,a.1,a.2,b.1,b.2,c.1,c.2]

theorem vanishes {n : ℕ} (h : 3 ≤ n) (F : Field) (d : ℂ)
    (e : ∀ q, toC (F q) = d • sparse n q) : outlets F = 0 := by
  obtain ⟨a,b,c,u⟩ := fourZeros h
  have up (q : V3) (z : (sparse n q).1 = 0) : north (F q) = 0 := by
    have t : (toC (F q)).1 = 0 := by simp [e q,z]
    have r := congrArg Complex.re t
    have x := congrArg Complex.im t
    simp [toC] at r x
    simp [north,r,x]
  have dn (q : V3) (z : (sparse n q).2 = 0) : south (F q) = 0 := by
    have t : (toC (F q)).2 = 0 := by simp [e q,z]
    have r := congrArg Complex.re t
    have x := congrArg Complex.im t
    simp [toC] at r x
    simp [south,r,x]
  rw [outlets,up _ a,dn _ b,up _ c,dn _ u]
  rfl

end

end Seeker.Next218
