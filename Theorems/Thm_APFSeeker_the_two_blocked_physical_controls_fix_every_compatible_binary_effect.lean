/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_the_two_blocked_physical_controls_fix_every_compatible_binary_effect
title: The receiver need only exclude a positive assignment on each of two unreachable outcomes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: The receiver need only exclude a positive assignment on each of two unreachable outcomes. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_binary_effect_is_fixed_by_its_two_excluded_preparations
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

theorem shuts (hc : 1 ≤ C) (p : paid C hr x w s) (n : ℕ) :
    ¬ remaining C x w ⟨gTwo,stageWord s n⟩ := by
  rw [stageIff hc p,← halved]
  exact not_lt.mpr (le_of_eq (compatible (received s)).2)

theorem identified (hc : 1 ≤ C) (p : paid C hr x w s) {m n : ℕ} {A : Mx 2}
    (a : valid A)
    (first : 0 < chance s A → remaining C x w ⟨gTwo,stageWord s m⟩)
    (second : 0 < chance (opposite s) (1-A) →
      remaining C x ((w.append (nativeWord 0)).append (nativeWord 0))
        ⟨gTwo,stageWord (opposite s) n⟩) :
    A = screen s ∧ 1-A = screen (opposite s) := by
  have q : paid C hr x ((w.append (nativeWord 0)).append (nativeWord 0)) (opposite s) :=
    turnPaid (turnPaid p 0) 0
  have d : chance s A = 0 := le_antisymm
    (not_lt.mp (fun pos => shuts hc p m (first pos)))
    (by rw [← halved]; exact (stateBounds (received s) a).1)
  have e : chance (opposite s) (1-A) = 0 := le_antisymm
    (not_lt.mp (fun pos => shuts hc q n (second pos)))
    (by rw [← halved]; exact (stateBounds (received (opposite s)) (flipValid a)).1)
  have h := forcedMatrix p a d e
  exact ⟨h,by rw [h,oppositeEffect p]⟩

end Seeker.Serial315
