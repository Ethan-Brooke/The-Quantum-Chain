/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_the_two_represented_successor_effects_are_equal_matrices_on_every_input
title: The two serial effects coincide on all states and the unchanged event keeps its first matrix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: The two serial effects coincide on all states and the unchanged event keeps its first matrix. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_second_branch_can_be_tested_again_on_a_different_axis
import Theorems.Thm_APFSeeker_a_later_binary_question_cannot_change_the_first_weight_in_the_represented_sequence

set_option autoImplicit false

namespace Seeker.Serial315
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

open Seeker.Odds313

open Seeker.Refine314

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem matrices (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let Q := screen t
    let D := screen s
    Q * (1-D) * Q = (1/2 : ℝ) • Q ∧ Q * D * Q = (1/2 : ℝ) • Q ∧
    (∀ a : ℝ, Q * (1-D) * Q = a • Q ↔ a = 1/2) := by
  intro t Q D
  obtain ⟨i,j⟩ := secondHalf hc p l r
  have eq (u : Room) (h : chance (opposite t) (screen u) = 1/2) :
      Q * screen u * Q = (1/2 : ℝ) • Q := by
    have validU : valid (screen u) := flipValid (rayData (received u)).2.2.1
    have c := compression (received (opposite t)) validU.1
    have half : state (received (opposite t)).1 (screen u) = 1/2 := (halved _ _).trans h
    rw [target (turnPaid p 0),half] at c
    exact c
  have m : Q * (1-D) * Q = (1/2 : ℝ) • Q := by
    unfold D
    rw [← oppositeEffect p]
    exact eq _ j
  refine ⟨m,eq _ i,?_⟩
  intro a
  rw [m]
  constructor
  · intro h
    have hq : chance s Q = 1/2 := (signature hc p l r).1
    have g := congrArg (state (unitPair s)) h
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,halved,hq] at g
    linarith
  · intro h
    rw [h]

theorem pin (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) {E F G : Mx 2}
    (e : valid E) (f : valid F) (norm : G + E + F = 1) :
    let t := after 0 s
    let u := w.append (nativeWord 0)
    let y0 := landed t 3 (opposite t)
    (0 < chance t E → remaining C x u ⟨gTwo,refined s 1⟩) →
    (0 < chance t F → remaining C x u ⟨gTwo,refined s 2⟩) →
    chance (opposite t) E = chance y0 (screen (opposite s)) →
    chance (opposite t) F = chance y0 (screen s) →
    G = 1-screen t ∧ E = (1/2 : ℝ) • screen t ∧ F = E := by
  intro t u y0 liveE liveF readE readF
  have d : valid (screen s) := flipValid (rayData (received s)).2.2.1
  have ref : alignedAt 3 (opposite t) := (reference p (l.trans r.symm) 3).2
  rw [oppositeEffect p] at readE
  have j : chance (opposite t) F = chance y0 (1-(1-screen s)) := by
    rw [sub_sub_cancel]; exact readF
  obtain ⟨g,_,i,k⟩ := anySplit hc (turnPaid p 0) ref (leftNext s) (rightNext s)
    (flipValid d) e f norm liveE liveF readE j
  have h := matrices hc p l r
  rw [sub_sub_cancel] at k
  have a := i.trans h.1
  exact ⟨g,a,(k.trans h.2.1).trans a.symm⟩

end Seeker.Serial315
