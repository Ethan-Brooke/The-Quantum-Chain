/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_short_complete_lists_and_a_single_physical_exclusion_determine_all_later_readings
title: Normalizing short complete experiments fixes the reading of every later effect at a certain branch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: Normalizing short complete experiments fixes the reading of every later effect at a certain branch. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_certain_control_and_the_three_blocked_experiments_use_only_the_original_prefix_keys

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

theorem certainty (hc : 1 ≤ C) (p : paid C hr x w s)
    {J : Mx 2 → ℝ} {outside : OccMs 2 → ℝ}
    (h : booked C x w s J outside) (absent : ∀ m : OccMs 2, m.1 ≤ 3 → outside m = 0) :
    (∀ A, valid A → J A = chance s A) ∧
    ∀ m : OccMs 2,
      (∀ i, J (m.2.1 i).1 = (occupantFragment 2).weight (received s) (m.2.1 i)) ∧
      (∀ i, 0 ≤ J (m.2.1 i).1) ∧ ∑ i, J (m.2.1 i).1 = 1 := by
  have hJ : small J := by
    intro m hm
    obtain ⟨a,b⟩ := h.1 m hm
    rw [absent m hm,zero_add] at b
    exact ⟨a,b⟩
  have eq : J (screen s) = 0 := le_antisymm
    (not_lt.mp (fun pos => darkAfter hc p (h.2 pos)))
    (binary (by decide) hJ (flipValid (rayData (received s)).2.2.1)).1
  exact ⟨fun A a => (fixed (by decide) hJ (received s) eq a).trans (halved s A),
    everyOutcome (by decide) hJ (received s) eq⟩

theorem atBranch (hc : 1 ≤ C) (p : paid C hr x w s) (n k : ℕ)
    {J : Mx 2 → ℝ} {outside : OccMs 2 → ℝ}
    (h : booked C x (controlEnd w s n) (atControl s n) J outside)
    (nonneg : ∀ m : OccMs 2, m.1 ≤ 3 → 0 ≤ outside m)
    (possibleOther : ∀ m : OccMs 2, m.1 ≤ 3 → 0 < outside m →
      remaining C x (controlWord w) ⟨gTwo,stageWord (opposite s) k⟩) :
    ∀ A, valid A → J A = chance (atControl s n) A := by
  obtain ⟨_,_,q,_,_,off,_⟩ := controls hc p n k
  apply (certainty hc q h ?_).1
  exact fun m hm => le_antisymm
    (not_lt.mp (fun pos => off (possibleOther m hm pos))) (nonneg m hm)

end Seeker.Certain316
