/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_copy_and_any_number_of_knocks_leave_the_original_task_live_at_the_same_three_keys
title: Copying the first interior then turning its ring sets the relative orientation on the original paid prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: Copying the first interior then turning its ring sets the relative orientation on the original paid prefix. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ACopyAndKnocksAfterAReceiverTest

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

theorem nextAngle {n : ℕ} (p : paid C hr x w s) (h : alignedAt n s) :
    alignedAt (n+1) (after 0 s) := by
  unfold alignedAt
  rw [signTurn _ p.2.2.1.2.2,signOther _ 0 1 (by decide),rotate,h]

theorem setting (p : paid C hr x w s) (n : ℕ) :
    paid C hr x (w.append (turns n)) (resetTo n s) ∧ alignedAt n (resetTo n s) := by
  induction n with
  | zero =>
    have d := (copied s).2.2
    constructor
    · apply appendPaid p Seeker.Self232.prepare ⟨twins s,⟨trivial,rfl⟩,rfl⟩ _ probeCosts.1
      refine ⟨taskWith C hr s (twins s).2 p.2.2.1.1 d,d,?_⟩
      intro j
      rw [(copied s).2.1 j]
      exact p.2.2.1.2.2 0
    · change signAt (twins s) 0 = signAt (twins s) 1
      unfold signAt
      rw [(copied s).2.1 0,(copied s).2.1 1]
  | succ n ih =>
    rw [turns,resetTo,← Word.append_assoc]
    exact ⟨turnPaid ih.1 0,nextAngle ih.1 ih.2⟩

theorem reference (p : paid C hr x w s) (h : signAt s 0 = signAt s 1) (n : ℕ) :
    (∃ u : Offer, paid C hr x (w.append u) (frameAt n s)) ∧ alignedAt n (frameAt n s) := by
  induction n with
  | zero =>
    refine ⟨⟨.nil gTwo,?_⟩,h⟩
    simpa only [Word.append_nil,frameAt] using p
  | succ n ih =>
    obtain ⟨⟨u,g⟩,a⟩ := ih
    refine ⟨⟨u.append (nativeWord 0),?_⟩,nextAngle g a⟩
    rw [← Word.append_assoc]
    exact turnPaid g 0

end Seeker.Serial315
