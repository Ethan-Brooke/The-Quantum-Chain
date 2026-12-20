/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_a_later_binary_question_cannot_change_the_first_weight_in_the_represented_sequence
title: All splits into two complementary successor effects leave the other first event unchanged
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: All splits into two complementary successor effects leave the other first event unchanged. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_dark_input_and_one_certain_prefix_fix_any_sequential_effect_without_a_product_postulate
import Definitions.Def_APFSeeker_TheTwoRepeatableQuestionsOnOneAlignedPreparation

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

theorem conserving (p : paid C hr x w s) (A : Mx 2) :
    let Q := screen s
    Q * A * Q + Q * (1-A) * Q = Q := by
  intro Q
  rw [← add_mul,← mul_add,add_sub_cancel,mul_one]
  change screen s * screen s = screen s
  rw [← target p]
  exact (rayData (received (opposite s))).2.1

theorem anySplit (hc : 1 ≤ C) (p : paid C hr x w s)
    {n : ℕ} (ref : alignedAt n (opposite s)) (u v0 : Offer) {A E F G : Mx 2}
    (a : valid A) (e : valid E) (f : valid F) (norm : G + E + F = 1)
    (liveE : 0 < chance s E → remaining C x w ⟨gTwo,(stageWord s n).append u⟩)
    (liveF : 0 < chance s F → remaining C x w ⟨gTwo,(stageWord s n).append v0⟩)
    (readE : chance (opposite s) E = chance (landed s n (opposite s)) A)
    (readF : chance (opposite s) F = chance (landed s n (opposite s)) (1-A)) :
    G = 1-screen s ∧ E + F = screen s ∧
    E = screen s * A * screen s ∧ F = screen s * (1-A) * screen s := by
  have i := uniqueSerial hc p ref u a e liveE readE
  have j := uniqueSerial hc p ref v0 (flipValid a) f liveF readF
  have h : E + F = screen s := by rw [i,j]; exact conserving p A
  rw [add_assoc,h] at norm
  exact ⟨eq_sub_of_add_eq norm,h,i,j⟩

end Seeker.Serial315
