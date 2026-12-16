/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_every_link_table_leaves_at_least_eight_times_the_written_row_weight_at_four_outputs
title: A sharp local bound on four outgoing components for every quarter turn table and every opposed input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: A sharp local bound on four outgoing components for every quarter turn table and every opposed input. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_extreme_paths_feed_the_same_inner_cell_from_opposite_headings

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

theorem center (L : LinksQ) (J : Joint2) (h : north J.1 = 0) :
    sizeN (returning L J ⟨1,0,1⟩) = 2 * sizeN J.1 := by
  rw [sizeN,returning,(heads ..).1,(heads ..).2]
  exact ((congrArg₂ (· + ·) (outerX L J h (-1) (.inl rfl)).1
    (outerX L J h 1 (.inr rfl)).2)).trans (two_mul _).symm

theorem bound (L : LinksQ) (J : Joint2) (h : north J.1 = 0) :
    8 * sizeN J.1 ≤ outlets (rowOut L J) := by
  let G := pick 2 L (returning L J)
  have s : north (G ⟨1,0,2⟩) + south (G ⟨1,0,0⟩) = 2 * (2 * sizeN J.1) :=
    (splitAt L 2 (returning L J) ⟨1,0,1⟩).trans (congrArg (2 * ·) (center L J h))
  have a : north (rowOut L J ⟨2,0,2⟩) + south (rowOut L J ⟨0,0,2⟩) =
      2 * sizeN (G ⟨1,0,2⟩) := splitAt L 0 G ⟨1,0,2⟩
  have b : north (rowOut L J ⟨2,0,0⟩) + south (rowOut L J site) =
      2 * sizeN (G ⟨1,0,0⟩) := splitAt L 0 G ⟨1,0,0⟩
  have c : 0 ≤ south (G ⟨1,0,2⟩) := by unfold south; positivity
  have d : 0 ≤ north (G ⟨1,0,0⟩) := by unfold north; positivity
  rw [outlets,add_assoc (_ + _),a,b]
  unfold sizeN at s ⊢
  linarith only [s,c,d]

theorem sharp : sizeN (seed false).1 = 16 ∧ outlets (rowOut net (seed false)) = 128 := by
  exact ⟨rfl,rfl⟩

end

end Seeker.Next218
