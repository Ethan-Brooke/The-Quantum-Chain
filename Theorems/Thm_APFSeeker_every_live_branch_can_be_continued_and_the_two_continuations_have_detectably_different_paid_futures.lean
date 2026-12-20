/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_every_live_branch_can_be_continued_and_the_two_continuations_have_detectably_different_paid_futures
title: The two optional endings of a successful detector have different original paid futures at no additional key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: The two optional endings of a successful detector have different original paid futures at no additional key. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_successful_relative_sign_test_leaves_every_original_charged_continuation_unchanged

set_option autoImplicit false

namespace Seeker.Refine314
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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem ending (hc : 1 ≤ C) (p : paid C hr x w s) (r : Room)
    (go : remaining C x w ⟨gTwo,ask r⟩) (i : Fin 2) :
    paid C hr x (w.append (tag r i)) (after i (result r s)) := by
  rw [tag,← Word.append_assoc]
  exact turnPaid (success hc p r go).1 i

theorem offered (hc : 1 ≤ C) (p : paid C hr x w s) (r : Room) (i : Fin 2) :
    remaining C x w ⟨gTwo,tag r i⟩ ↔ 0 < chance s (screen r) := by
  rw [← native hc p]
  constructor
  · intro h
    obtain ⟨z,run⟩ := (p.2.2.2.2.2 (tag r i)).mp h |>.1
    obtain ⟨t,a,_⟩ := (executes_append step (ask r) (nativeWord i) s z).mp run
    exact (paidTest hc p _).2.2.1.mpr ((executes s _).mp ⟨t,a⟩)
  · intro h
    exact (ending hc p r h i).2.1

theorem different (hc : 1 ≤ C) (p : paid C hr x w s) (r : Room)
    (go : remaining C x w ⟨gTwo,ask r⟩) :
    remaining C x (w.append (tag r 0)) ≠ remaining C x (w.append (tag r 1)) := by
  intro eq
  have a := ending hc p r go 0
  have b := ending hc p r go 1
  have e := contexts (allCells eq a.1 b.1 a.2.1 b.2.1
    (by rw [a.2.2.2.1]) (by rw [b.2.2.2.1]))
  have ne : ∀ z : Signs, spin z ≠ z := by decide
  have l : signAt (after 0 (result r s)) 0 = signAt (after 1 (result r s)) 0 := by
    unfold signAt
    rw [e]
  rw [signTurn _ (success hc p r go).1.2.2.1.2.2,signOther _ 1 0 (by decide)] at l
  exact ne _ l

end Seeker.Refine314
