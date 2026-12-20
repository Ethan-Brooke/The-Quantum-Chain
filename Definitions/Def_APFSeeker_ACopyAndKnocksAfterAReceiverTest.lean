/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_ACopyAndKnocksAfterAReceiverTest
title: Two successive questions can use a copied interior and a chosen number of original knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: Two successive questions can use a copied interior and a chosen number of original knocks. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_has_one_protected_question_and_two_distinct_swappable_endings_at_three_keys
import Theorems.Thm_APFSeeker_an_exchange_before_and_after_the_test_matches_its_opposite_on_the_entire_paid_domain
import Theorems.Thm_APFSeeker_the_occupant_fragment_reads_every_fraction_on_the_same_three_native_offers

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

def turns : ℕ → Offer
  | 0 => Seeker.Self232.prepare
  | n+1 => (turns n).append (nativeWord 0)

def resetTo : ℕ → Room → Room
  | 0, y => twins y
  | n+1, y => after 0 (resetTo n y)

def frameAt : ℕ → Room → Room
  | 0, s => s
  | n+1, s => after 0 (frameAt n s)

def stageWord (r : Room) (n : ℕ) : Offer := (ask r).append (turns n)

def landed (r : Room) (n : ℕ) (y : Room) : Room := resetTo n (result r y)

def rotate : ℕ → Signs → Signs
  | 0, a => a
  | n+1, a => spin (rotate n a)

def alignedAt (n : ℕ) (s : Room) : Prop := signAt s 0 = rotate n (signAt s 1)

end Seeker.Serial315
