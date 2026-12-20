/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_TheCompleteHistoryReadingAtACertainReceiverCut
title: Weights of whole histories indexed by the following effect and tested on short measurements
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: Weights of whole histories indexed by the following effect and tested on short measurements. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_single_original_service_supplies_repeatable_half_and_quarter_readings_with_the_whole_three_key_bill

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

def controlWord (w : Offer) : Offer := (w.append (nativeWord 0)).append (nativeWord 0)

def atControl (r : Room) (n : ℕ) : Room := landed r n (opposite r)

def controlEnd (w : Offer) (r : Room) (n : ℕ) : Offer :=
  (controlWord w).append (stageWord r n)

/-- An outcome shared across subsequent lists has one earlier matrix.
The outside matrix may depend on the whole list. -/
noncomputable def total (F : Mx 2 → Mx 2) (m : OccMs 2) : Mx 2 :=
  ∑ i, F (m.2.1 i).1

/-- Only tests of positive weight on three actually blocked controls. -/
def checks (C : NNReal) (x : Room) (w : Offer) (r : Room) (n k : ℕ)
    (F : Mx 2 → Mx 2) : Prop :=
  (∀ A, valid A → valid (F A)) ∧
  (∀ m : OccMs 2, m.1 ≤ 3 →
    valid (total F m) ∧
    (0 < chance r (total F m) → remaining C x w ⟨gTwo,stageWord r n⟩) ∧
    (0 < chance (opposite r) (1-total F m) →
      remaining C x (controlWord w) ⟨gTwo,stageWord (opposite r) k⟩)) ∧
  (0 < chance (opposite r) (F (screen (atControl r n))) →
    remaining C x (controlEnd w r n) ⟨gTwo,ask (atControl r n)⟩)

/-- The weights J are of complete events at the earlier cut.
The term for going outside the prefix can depend on the later list. -/
def booked (C : NNReal) (x : Room) (u : Offer) (y : Room)
    (J : Mx 2 → ℝ) (outside : OccMs 2 → ℝ) : Prop :=
  (∀ m : OccMs 2, m.1 ≤ 3 →
    (∀ i, 0 ≤ J (m.2.1 i).1) ∧ outside m + ∑ i, J (m.2.1 i).1 = 1) ∧
  (0 < J (screen y) → remaining C x u ⟨gTwo,ask y⟩)

noncomputable def pull (r : Room) (n : ℕ) (A : Mx 2) : Mx 2 :=
  chance (atControl r n) A • screen r

/-- A control in which the length of the following list may enter the weight. -/
noncomputable def bias (p q : ℝ) : ℝ := p * (p + 2*q*(1-p))

noncomputable def listed (y s : Room) (k : ℕ) (A : Mx 2) : ℝ :=
  if k = 2 then bias (chance y A) (chance s A) else chance y A

end Seeker.Certain316
