/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_TheTwoRepeatableQuestionsOnOneAlignedPreparation
title: Four fixed words test two reference pairs and prepare their corresponding successor directions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: Four fixed words test two reference pairs and prepare their corresponding successor directions. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_successful_word_can_be_repeated_and_excludes_the_other_on_the_reached_receiver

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

def leftFirst (s : Room) := stageWord (opposite (after 0 s)) 1
def rightFirst (s : Room) := stageWord (after 0 s) 3
def leftNext (s : Room) := stageWord (opposite s) 0
def rightNext (s : Room) := stageWord s 2

def refined (s : Room) : Fin 3 → Offer :=
  ![leftFirst s,(rightFirst s).append (leftNext s),(rightFirst s).append (rightNext s)]

def tested (C : NNReal) (hr : Respects C) (x : Room) (w : Offer)
    (s : Room) (good bad : Offer) (y : Room) : Prop :=
  paid C hr x (w.append good) y ∧ Executes step good s y ∧
  remaining C x (w.append good) ⟨gTwo,good⟩ ∧
  ¬ remaining C x (w.append good) ⟨gTwo,bad⟩

def recovers (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  let t := after 0 s
  let a := landed (opposite t) 1 s
  let b := landed t 3 s
  tested C hr x w s (leftFirst s) (rightFirst s) a ∧
  tested C hr x w s (rightFirst s) (leftFirst s) b ∧
  tested C hr x (w.append (rightFirst s)) b (leftNext s) (rightNext s)
    (landed (opposite s) 0 b) ∧
  tested C hr x (w.append (rightFirst s)) b (rightNext s) (leftNext s)
    (landed s 2 b)

end Seeker.Serial315
