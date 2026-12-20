/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_one_costed_history_question_can_change_its_assigned_weight_without_any_change_in_which_words_execute
title: All direct tests and every individually normalized list can still leave the continuity across lists open
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: All direct tests and every individually normalized list can still leave the continuity across lists open. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_changing_the_assignment_with_the_list_size_still_preserves_every_complete_support_and_total
import Theorems.Thm_APFSeeker_a_measurement_made_only_of_the_native_two_ring_screens_has_exactly_two_entries
import Theorems.Thm_APFSeeker_certainty_of_the_same_initial_read_does_not_require_the_same_internal_update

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

theorem sharp (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let b := atControl t 3
    let A := 1-screen s
    let f := fun k => listed b s k A • screen t
    chance b A = 1/2 ∧
    chance (opposite t) (f 2) = 3/4 ∧ chance (opposite t) (f 3) = 1/2 ∧
    (∀ (y z : Room) (v : Offer), paid C hr y v z →
      ∀ k, remaining C y v ⟨gTwo,refined s 1⟩ ↔ 0 < chance z (f k)) ∧
    (∃ (m d : OccMs 2) (i : Fin m.1) (j : Fin d.1),
      m.1 = 2 ∧ d.1 = 3 ∧ m.2.1 i = d.2.1 j ∧
      (m.2.1 i).1 = A ∧
      listed b s m.1 (m.2.1 i).1 = 3/4 ∧ listed b s d.1 (d.2.1 j).1 = 1/2) ∧
    (∀ m : OccMs 2, (∀ i, ∃ z : Room, (m.2.1 i).1 = screen z) →
      ∑ i, listed b s 2 (m.2.1 i).1 = 1) := by
  intro t b A f
  have h : chance b (screen s) = 1/2 := (distinguish hc p l r).2.2.2.2.2.1
  obtain ⟨i,j,g,_⟩ := menuScores (turnPaid p 0) s 3 h
  refine ⟨i,j,g,?_,menus b s h,onScreens b s⟩
  intro y z v q k
  have a : valid A := flipValid (flipValid (rayData (received s)).2.2.1)
  have pos : 0 < listed b s k A := (compare b s k a).2.1.mpr (by rw [i]; norm_num)
  have scale : chance z (f k) = chance z (screen t) * listed b s k A := by
    unfold f
    rw [← halved,map_smul,halved,smul_eq_mul,mul_comm]
  rw [scale,mul_pos_iff_of_pos_right pos]
  exact (later hc p l r q _ 0 (secondHalf hc p l r).2).1

end Seeker.Certain316
