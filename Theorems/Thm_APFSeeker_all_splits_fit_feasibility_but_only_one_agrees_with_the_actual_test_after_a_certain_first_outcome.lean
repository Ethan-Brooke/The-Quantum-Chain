/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_all_splits_fit_feasibility_but_only_one_agrees_with_the_actual_test_after_a_certain_first_outcome
title: The numerical split is unique once the next reading agrees on the control where the first stage is certain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: The numerical split is unique once the next reading agrees on the control where the first stage is certain. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_three_fixed_words_have_the_predicted_support_on_every_paid_receiver
import Theorems.Thm_APFSeeker_the_two_represented_successor_effects_are_equal_matrices_on_every_input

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

theorem ambiguity (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) {a : ℝ} (lo : 0 < a) (hi : a < 1) :
    let t := after 0 s
    let ctrl := opposite t
    let u := ((w.append (nativeWord 0)).append (nativeWord 0)).append (nativeWord 0)
    let b := landed t 3 ctrl
    (∀ (y z : Room) (v : Offer), paid C hr y v z →
      supported C y v z (refined s) (threeWay t a)) ∧
    paid C hr x u ctrl ∧ chance ctrl (screen t) = 1 ∧
    paid C hr x (u.append (rightFirst s)) b ∧
    paid C hr x (u.append (refined s 1)) (landed (opposite s) 0 b) ∧
    paid C hr x (u.append (refined s 2)) (landed s 2 b) ∧
    (chance ctrl (threeWay t a 1) = chance b (screen (opposite s)) ↔ a = 1/2) := by
  intro t ctrl u b
  have j := turnPaid p 0
  have k : paid C hr x u ctrl := turnPaid (turnPaid j 0) 0
  have one : chance ctrl (screen t) = 1 := by
    rw [← target j,← halved]
    exact (rayData (received ctrl)).2.2.2
  have pos : 0 < chance ctrl (screen t) := by rw [one]; norm_num
  obtain ⟨m,d⟩ := secondHalf hc p l r
  have c := (later hc p l r k _ 0 d).2 pos
  have e := (later hc p l r k _ 2 m).2 pos
  refine ⟨?_,k,one,(stagePaid hc k t 3 pos).1,c.1,e.1,?_⟩
  · intro y z v q
    refine ⟨(lists t lo hi).2.1,?_⟩
    intro i
    fin_cases i
    · exact (allInputs hc p l r q).2 0
    · change _ ↔ 0 < chance z (threeWay t a 1)
      rw [(weights z t a).2.1,mul_pos_iff_of_pos_left lo]
      exact (later hc p l r q _ 0 d).1
    · change _ ↔ 0 < chance z (threeWay t a 2)
      rw [(weights z t a).2.2,mul_pos_iff_of_pos_left (sub_pos.mpr hi)]
      exact (later hc p l r q _ 2 m).1
  · have half : chance b (screen (opposite s)) = 1/2 := c.2.1
    rw [(weights ctrl t a).2.1,one,mul_one,half]

end Seeker.Serial315
