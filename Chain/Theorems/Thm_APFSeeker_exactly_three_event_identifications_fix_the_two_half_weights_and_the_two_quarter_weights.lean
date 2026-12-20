/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_exactly_three_event_identifications_fix_the_two_half_weights_and_the_two_quarter_weights
title: The two exchange symmetries and the protected event are separately necessary for the calibrated short measurement readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: The two exchange symmetries and the protected event are separately necessary for the calibrated short measurement readings. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fixed_native_lists_give_the_same_paid_support_for_every_strict_division_of_the_other_event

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

/-- B and T are indexed by occurrences. No cross-menu identification is built in. -/
theorem rates (B : Fin 2 → ℝ) (T : Fin 3 → ℝ)
    (binarySum : B 0 + B 1 = 1) (threeSum : T 0 + T 1 + T 2 = 1) :
    (B 0 = B 1 ∧ T 1 = T 2 ∧ B 0 = T 0) ↔
    (B 0 = 1/2 ∧ B 1 = 1/2 ∧ T 0 = 1/2 ∧ T 1 = 1/4 ∧ T 2 = 1/4) := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a.trans b.symm,d.trans e.symm,a.trans c.symm⟩

/-- A probability attached to the offered word at this cut has no menu argument.
The two exchange conditions on probabilities are explicit. -/
theorem onWords (r : Room) (f : Offer → ℝ)
    (binarySum : f (coarse r 0) + f (coarse r 1) = 1)
    (threeSum : f (fine r 0) + f (fine r 1) + f (fine r 2) = 1)
    (pre : f (coarse r 0) = f (coarse r 1))
    (post : f (fine r 1) = f (fine r 2)) :
    f (fine r 0) = 1/2 ∧ f (fine r 1) = 1/4 ∧ f (fine r 2) = 1/4 ∧
    f (coarse r 1) = f (fine r 1) + f (fine r 2) := by
  obtain ⟨_,a,b,c,d⟩ := (rates (fun i => f (coarse r i)) (fun i => f (fine r i))
    binarySum threeSum).mp ⟨pre,post,rfl⟩
  exact ⟨b,c,d,by rw [a,c,d]; norm_num⟩

theorem balanced (s r : Room) (half : chance s (screen r) = 1/2) (a : ℝ) :
    (chance s (threeWay r a 1) = chance s (threeWay r a 2) ↔ a = 1/2) ∧
    chance s (threeWay r (1/2) 0) = 1/2 ∧
    chance s (threeWay r (1/2) 1) = 1/4 ∧ chance s (threeWay r (1/2) 2) = 1/4 ∧
    rival s (threeWay r (1/2) 0) + rival s (threeWay r (1/2) 1) +
      rival s (threeWay r (1/2) 2) = 13/16 := by
  obtain ⟨x,y,z⟩ := weights s r (1/2)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [(weights s r a).2.1,(weights s r a).2.2,half]
    constructor <;> intro e <;> linarith
  · norm_num [x,half]
  · norm_num [y,half]
  · norm_num [z,half]
  · norm_num [rival,tilt,x,y,z,half]

/-- Each example keeps positivity and both normalizations. It respects exactly
two of the three identifications, with the indicated one missing. -/
theorem controls :
    ∀ k : Fin 3, ∃ (B : Fin 2 → ℝ) (T : Fin 3 → ℝ),
      (∀ i, 0 < B i) ∧ (∀ j, 0 < T j) ∧ B 0 + B 1 = 1 ∧ T 0 + T 1 + T 2 = 1 ∧
      (B 0 = B 1 ↔ k ≠ 0) ∧ (T 1 = T 2 ↔ k ≠ 1) ∧ (B 0 = T 0 ↔ k ≠ 2) := by
  have last (x y z : ℝ) : ![x,y,z] (2 : Fin 3) = z := rfl
  intro k
  fin_cases k
  · refine ⟨![1/3,2/3],![1/3,1/3,1/3],?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · norm_num [last]
      decide
  · refine ⟨![1/2,1/2],![1/2,1/6,1/3],?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · norm_num [last]
      decide
  · refine ⟨![1/2,1/2],![1/3,1/3,1/3],?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · norm_num [last]
      decide

end Seeker.Refine314
