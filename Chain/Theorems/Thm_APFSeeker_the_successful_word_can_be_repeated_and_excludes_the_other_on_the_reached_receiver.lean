/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_the_successful_word_can_be_repeated_and_excludes_the_other_on_the_reached_receiver
title: The next test can repeat a success while its complementary test is blocked on the reached room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: The next test can repeat a success while its complementary test is blocked on the reached room. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fixed_followup_stage_has_exactly_the_guard_of_the_original_offer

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

theorem stable {r d : Room} {n : ℕ} (hc : 1 ≤ C) (p : paid C hr x w s)
    (ref : alignedAt n r) (e : screen z = ray (received r))
    (other : screen d = 1-screen z) (m : ℕ) (go : 0 < chance s (screen z)) :
    let u := w.append (stageWord z n)
    let b := landed z n s
    paid C hr x u b ∧
    (∀ A, valid A → chance b A = chance r A) ∧
    chance b (screen z) = 1 ∧ chance b (screen d) = 0 ∧
    paid C hr x (u.append (stageWord z n)) (landed z n b) ∧
    ¬ remaining C x u ⟨gTwo,stageWord d m⟩ := by
  intro u b
  have h : paid C hr x u b := (stagePaid hc p z n go).1
  have eq : ∀ A, valid A → chance b A = chance r A :=
    fun _ a => (conditionalRead hc p ref e go a).1
  have one : chance b (screen z) = 1 := by
    rw [e,eq _ (rayData (received r)).2.2.1,← halved]
    exact (rayData (received r)).2.2.2
  have nil : chance b (screen d) = 0 := by
    rw [other,← halved,map_sub,sizeOne,halved,one,sub_self]
  refine ⟨h,eq,one,nil,(stagePaid hc h z n (by rw [one]; norm_num)).1,?_⟩
  rw [stageIff hc h,nil]
  exact lt_irrefl _

end Seeker.Serial315
