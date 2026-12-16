/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_two_extreme_paths_feed_the_same_inner_cell_from_opposite_headings
title: Two disjoint routes each supply a full copy of the input weight to the inner cell
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: Two disjoint routes each supply a full copy of the input weight to the inner cell. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_link_preserves_both_outgoing_weights_and_each_relay_doubles_their_sum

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

open APFPaper6.MarkWorld (relay)

theorem outerY (L : LinksQ) (J : Joint2) (h : north J.1 = 0) (y : ℤ)
    (b : y = -1 ∨ y = 1) :
    sizeN (afterY L J ⟨0,y,0⟩) = sizeN J.1 ∧
    (north (afterY L J ⟨0,y,0⟩) = 0 ∨ south (afterY L J ⟨0,y,0⟩) = 0) := by
  have f := pureOut J.1 (.inl h)
  unfold afterY
  rw [sizeN,(heads ..).1,(heads ..).2]
  rcases b with rfl|rfl
  · change 0 + south (relay J.1) = _ ∧ (0 = 0 ∨ _)
    exact ⟨(zero_add _).trans f.2,Or.inl rfl⟩
  · change north (relay J.1) + 0 = _ ∧ (_ ∨ 0 = 0)
    exact ⟨(add_zero _).trans f.1,Or.inr rfl⟩

theorem outsideY (L : LinksQ) (J : Joint2) (p : V3) (s : p.x ≠ 0 ∨ p.z ≠ 0) :
    afterY L J p = zeroJ.1 := by
  have b : behind 1 p ≠ site := by
    intro e
    simp only [behind,site,V3.mk.injEq] at e
    exact s.elim (· e.1) (· e.2.2)
  have a : ahead 1 p ≠ site := by
    intro e
    simp only [ahead,site,V3.mk.injEq] at e
    exact s.elim (· e.1) (· e.2.2)
  apply zeroStep
  · simp [onlyAtJ,b]
  · simp [onlyAtJ,a]

theorem outerZ (L : LinksQ) (J : Joint2) (h : north J.1 = 0) (y : ℤ)
    (b : y = -1 ∨ y = 1) :
    sizeN (afterZ L J ⟨0,y,1⟩) = sizeN J.1 ∧ south (afterZ L J ⟨0,y,1⟩) = 0 := by
  obtain ⟨v,u⟩ := outerY L J h y b
  unfold afterZ
  rw [sizeN,(heads ..).1,(heads ..).2]
  change north (relay (afterY L J ⟨0,y,0⟩)) + south (relay (afterY L J ⟨0,y,2⟩)) = _ ∧
    south (relay (afterY L J ⟨0,y,2⟩)) = 0
  rw [outsideY L J ⟨0,y,2⟩ (Or.inr (by decide : (2:ℤ) ≠ 0)),(pureOut _ u).1,v]
  exact ⟨add_zero _, rfl⟩

theorem outerX (L : LinksQ) (J : Joint2) (h : north J.1 = 0) (y : ℤ)
    (b : y = -1 ∨ y = 1) :
    north (relay (afterX L J ⟨1,y,1⟩)) = sizeN J.1 ∧
    south (relay (afterX L J ⟨1,y,1⟩)) = sizeN J.1 := by
  obtain ⟨v,u⟩ := outerZ L J h y b
  have nil : afterZ L J ⟨2,y,1⟩ = zeroJ.1 := by
    apply zeroStep <;> apply outsideY <;> exact Or.inl (by decide : (2:ℤ) ≠ 0)
  have a : south (afterX L J ⟨1,y,1⟩) = 0 := by
    unfold afterX
    rw [(heads ..).2]
    change south (relay (afterZ L J ⟨2,y,1⟩)) = _
    rw [nil]
    rfl
  have c : sizeN (afterX L J ⟨1,y,1⟩) = sizeN J.1 := by
    rw [sizeN,a,add_zero,afterX,(heads ..).1]
    exact (pureOut _ (.inr u)).1.trans v
  have t := pureOut _ (.inr a)
  rwa [c] at t

end

end Seeker.Next218
