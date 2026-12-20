/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_the_fixed_native_lists_give_the_same_paid_support_for_every_strict_division_of_the_other_event
title: A whole interval of represented measurements fits exactly the same native offers on every paid source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: A whole interval of represented measurements fits exactly the same native offers on every paid source. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_more_knocks_on_one_ring_supply_the_complementary_reference_on_the_same_pair
import Theorems.Thm_APFSeeker_every_live_branch_can_be_continued_and_the_two_continuations_have_detectably_different_paid_futures
import Theorems.Thm_APFSeeker_the_two_and_three_effect_lists_are_actual_measurements_for_every_fraction_of_the_second_event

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

theorem splitSupport (hc : 1 ≤ C) (p : paid C hr x w s)
    {y r : Room} {v : Offer} (ref : paid C hr y v r)
    {a : ℝ} (lo : 0 < a) (hi : a < 1) :
    supported C x w s (coarse r) (two r) ∧
    supported C x w s (fine r) (threeWay r a) ∧
    coarse r 0 = fine r 0 ∧
    two r 0 = threeWay r a 0 ∧ two r 1 = threeWay r a 1 + threeWay r a 2 := by
  have same : remaining C x w ⟨gTwo,ask (opposite r)⟩ ↔
      0 < chance s (1-screen r) := by
    rw [← oppositeEffect ref]
    exact native hc p _
  obtain ⟨b,c,e⟩ := lists r lo hi
  refine ⟨⟨b,?_⟩,⟨c,?_⟩,rfl,e⟩
  · intro i
    fin_cases i
    · exact same
    · exact native hc p r
  · intro i
    fin_cases i
    · exact same
    · change remaining C x w ⟨gTwo,tag r 0⟩ ↔ 0 < chance s (threeWay r a 1)
      rw [offered hc p,(weights s r a).2.1,mul_pos_iff_of_pos_left lo]
    · change remaining C x w ⟨gTwo,tag r 1⟩ ↔ 0 < chance s (threeWay r a 2)
      rw [offered hc p,(weights s r a).2.2,mul_pos_iff_of_pos_left (sub_pos.mpr hi)]

theorem forcedFraction (s r : Room) (half : chance s (screen r) = 1/2)
    (a b : ℝ) :
    chance s (threeWay r a 1) = chance s (threeWay r b 1) ↔ a = b := by
  rw [(weights s r a).2.1,(weights s r b).2.1,half]
  constructor
  · intro e
    linarith
  · exact fun e => by rw [e]

end Seeker.Refine314
