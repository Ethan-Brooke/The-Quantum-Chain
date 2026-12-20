/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_two_normalized_binary_lists_cannot_use_just_the_post_test_paid_profile_even_at_a_fixed_launch
title: No single function of the surviving paid profile can value all admitted outcomes of two normalized binary comparisons
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: No single function of the surviving paid profile can value all admitted outcomes of two normalized binary comparisons. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_successful_relative_sign_test_leaves_every_original_charged_continuation_unchanged
import Theorems.Thm_APFSeeker_two_more_knocks_on_one_ring_supply_the_complementary_reference_on_the_same_pair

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

/-- The law can be chosen for this one source. Failed offers have zero weight.
Only successful branches use the proposed function of the paid future. -/
theorem noEndOnly (hc : 1 ≤ C) (p : paid C hr x w s)
    {y r : Room} {v : Offer} (ref : paid C hr y v r)
    (half : chance s (screen r) = 1/2)
    (F : (WordFrom Fr gTwo → Prop) → ℝ) (W : Room → ℝ)
    (absent : ¬ remaining C x w ⟨gTwo,ask s⟩ → W s = 0)
    (uses : ∀ z, remaining C x w ⟨gTwo,ask z⟩ →
      W z = F (remaining C x (w.append (ask z)))) :
    ¬ (W s + W (opposite s) = 1 ∧ W r + W (opposite r) = 1) := by
  have ea (z : Room) (h : 0 < chance s (screen z)) :
      W z = F (remaining C x w) := by
    have live := (native hc p z).mpr h
    rw [uses z live,(success hc p z live).2.2.2]
  have zero : chance s (screen s) = 0 :=
    (halved s (screen s)).symm.trans (compatible (received s)).2
  have dark := absent (by
    intro g
    have e := (native hc p s).mp g
    rw [zero] at e
    exact lt_irrefl _ e)
  have a := ea (opposite s) (by rw [otherWeight p,zero]; norm_num)
  have b := ea r (by rw [half]; norm_num)
  have c := ea (opposite r) (by rw [otherWeight ref,half]; norm_num)
  rintro ⟨first,second⟩
  linarith

end Seeker.Refine314
