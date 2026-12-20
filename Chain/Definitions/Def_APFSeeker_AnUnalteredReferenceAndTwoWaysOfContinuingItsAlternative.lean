/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_AnUnalteredReferenceAndTwoWaysOfContinuingItsAlternative
title: One guarded word is identical on both lists and the alternatives extend a second guarded word by one knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: One guarded word is identical on both lists and the alternatives extend a second guarded word by one knock. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_original_trial_calibrates_the_unit_fragment_by_a_dark_reference_and_a_live_turn_at_three_keys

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

abbrev Offer := Word Fr gTwo gTwo

def ask (s : Room) : Offer := detector (patternOf s)

def result (r s : Room) : Room := detected (patternOf r) s

def opposite (r : Room) : Room := after 0 (after 0 r)

def tag (r : Room) (i : Fin 2) : Offer := (ask r).append (nativeWord i)

def coarse (r : Room) : Fin 2 → Offer := ![ask (opposite r),ask r]

def fine (r : Room) : Fin 3 → Offer := ![ask (opposite r),tag r 0,tag r 1]

noncomputable def two (r : Room) : Fin 2 → Mx 2 := ![1-screen r,screen r]

noncomputable def threeWay (r : Room) (a : ℝ) : Fin 3 → Mx 2 :=
  ![1-screen r,a • screen r,(1-a) • screen r]

def supported (C : NNReal) (x : Room) (w : Offer) (s : Room) {n : ℕ}
    (u : Fin n → Offer) (E : Fin n → Mx 2) : Prop :=
  (∃ m : OccMs 2, ∃ h : m.1 = n, ∀ i : Fin n, (m.2.1 (Fin.cast h.symm i)).1 = E i) ∧
  ∀ i, (remaining C x w ⟨gTwo,u i⟩ ↔ 0 < chance s (E i))

end Seeker.Refine314
