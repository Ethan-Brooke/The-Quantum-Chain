/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_certainty_of_the_same_initial_read_does_not_require_the_same_internal_update
title: The same certain guard can prepare a different subsequent answer by changing only the followup knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: The same certain guard can prepare a different subsequent answer by changing only the followup knocks. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_certain_operation_preserves_all_two_ring_scores_but_changes_a_paid_future_at_cell_seventeen
import Theorems.Thm_APFSeeker_the_certain_control_fixes_sequential_readings_even_where_the_first_stage_has_smaller_weight

import Theorems.Thm_APFSeeker_a_list_dependent_change_of_binary_odds_preserves_zero_one_and_complements

set_option autoImplicit false

namespace Seeker.Certain316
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

open Seeker.Serial315

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem distinguish (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let v0 := w.append (nativeWord 0)
    let u := controlWord v0
    let c := opposite t
    let b := atControl t 3
    let a := atControl t 0
    paid C hr x u c ∧ chance c (screen t) = 1 ∧
    paid C hr x (controlEnd v0 t 3) b ∧ paid C hr x (controlEnd v0 t 0) a ∧
    chance c (screen s) = 1/2 ∧ chance b (screen s) = 1/2 ∧ chance a (screen s) = 0 ∧
    paid C hr x ((controlEnd v0 t 3).append (rightNext s)) (landed s 2 b) ∧
    ¬ remaining C x (controlEnd v0 t 0) ⟨gTwo,rightNext s⟩ := by
  intro t v0 u c b a
  obtain ⟨q,unit,g,eq,_⟩ := change hc p l r
  have half : chance c (screen s) = 1/2 := (secondHalf hc p l r).1
  have same : chance b (screen s) = 1/2 :=
    (eq _ (flipValid (rayData (received s)).2.2.1)).trans half
  have pos : 0 < chance c (screen t) := by rw [unit]; norm_num
  obtain ⟨paid0,d⟩ := stagePaid hc q t 0 pos
  have align : alignedAt 0 s := l.trans r.symm
  have dark : chance a (screen s) = 0 := alignedDark d align
  have done0 := (stagePaid hc g s 2 (by rw [same]; norm_num)).1
  refine ⟨q,unit,g,paid0,half,same,dark,done0,?_⟩
  have aa : paid C hr x (controlEnd v0 t 0) a := paid0
  rw [rightNext,stageIff hc aa,dark]
  exact lt_irrefl _

theorem identicalTests (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let v0 := w.append (nativeWord 0)
    let b := atControl t 3
    let u := controlEnd v0 t 3
    chance b (screen (opposite s)) = 1/2 ∧
    (∀ d : Room, ∀ n k : ℕ, remaining C x u ⟨gTwo,stageWord d n⟩ ↔
      0 < listed b s k (screen d)) ∧
    paid C hr x (u.append (leftNext s)) (landed (opposite s) 0 b) ∧
    paid C hr x (u.append (rightNext s)) (landed s 2 b) := by
  intro t v0 b u
  obtain ⟨_,_,g,eq,_⟩ := change hc p l r
  have q : paid C hr x u b := g
  have half : chance b (screen (opposite s)) = 1/2 :=
    (eq _ (flipValid (rayData (received (opposite s))).2.2.1)).trans (secondHalf hc p l r).2
  obtain ⟨_,_,_,_,_,_,_,d,_⟩ := distinguish hc p l r
  refine ⟨half,?_,(stagePaid hc q (opposite s) 0 (by rw [half]; norm_num)).1,d⟩
  intro r0 n k
  rw [stageIff hc q]
  exact (compare b s k (A := screen r0) (flipValid (rayData (received r0)).2.2.1)).2.1.symm

end Seeker.Certain316
