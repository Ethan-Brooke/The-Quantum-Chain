/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_changing_the_assignment_with_the_list_size_still_preserves_every_complete_support_and_total
title: Complete positive effect lists with the same support and fixed outside entry can disagree on the weight of one effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: Complete positive effect lists with the same support and fixed outside entry can disagree on the weight of one effect. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_alternative_rates_are_normalized_on_every_single_measurement_even_beyond_three
import Theorems.Thm_APFSeeker_the_fixed_assignment_exists_and_every_short_control_check_has_an_exact_converse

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

theorem alternative (s y : Room) (n : ℕ) (m : OccMs 2) :
    let F := fun A => listed (atControl s n) y m.1 A • screen s
    total F m = screen s ∧
    ∀ A, valid A → valid (F A) ∧
      (∀ z, (0 < chance z (F A) ↔ 0 < chance z (pull s n A)) ∧
        (chance z (F A) = 1 ↔ chance z (pull s n A) = 1)) := by
  intro F
  constructor
  · unfold total F
    rw [← Finset.sum_smul,(ratesFor _ _ m).2,one_smul]
  intro A a
  obtain ⟨lo,pos,top,sum⟩ := compare (atControl s n) y m.1 a
  have up : listed (atControl s n) y m.1 A ≤ 1 :=
    by linarith [(compare (atControl s n) y m.1 (flipValid a)).1]
  have b : valid (screen s) := flipValid (rayData (received s)).2.2.1
  refine ⟨scaleValid b lo up,?_⟩
  intro z
  have d := nonnegative z b
  have e := nonnegative (atControl s n) a
  have eq : chance z (F A) = chance z (screen s) * listed (atControl s n) y m.1 A := by
    unfold F
    rw [← halved,map_smul,halved,smul_eq_mul,mul_comm]
  rw [eq,score]
  have atOne (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
      p*q = 1 ↔ p = 1 ∧ q = 1 := by
    constructor
    · intro j
      exact ⟨le_antisymm hp' (j ▸ mul_le_of_le_one_right hp hq'),
        le_antisymm hq' (j ▸ mul_le_of_le_one_left hq hp')⟩
    · rintro ⟨rfl,rfl⟩
      rw [one_mul]
  constructor
  · rcases d.1.eq_or_lt with g | g
    · rw [← g,zero_mul,zero_mul]
    · rwa [mul_pos_iff_of_pos_left g,mul_pos_iff_of_pos_left g]
  · rw [atOne _ _ d.1 d.2 lo up,atOne _ _ d.1 d.2 e.1 e.2,top]

theorem menuScores (p : paid C hr x w s) (z : Room) (n : ℕ)
    (h : chance (atControl s n) (screen z) = 1/2) :
    let y0 := atControl s n
    let A := 1-screen z
    let u := fun k => listed y0 z k A • screen s
    chance y0 A = 1/2 ∧
    chance (opposite s) (u 2) = 3/4 ∧ chance (opposite s) (u 3) = 1/2 ∧
    u 2 ≠ u 3 := by
  intro y0 A u
  have hz : chance z A = 1 := by unfold A; rw [← halved,map_sub,sizeOne,halved,zero,sub_zero]
  have hy : chance y0 A = 1/2 := by unfold A y0; rw [← halved,map_sub,sizeOne,halved,h]; norm_num
  have e (k : ℕ) : chance (opposite s) (u k) = listed y0 z k A := by
    unfold u
    rw [← halved,map_smul,halved,one p,smul_eq_mul,mul_one]
  have i : chance (opposite s) (u 2) = 3/4 := by rw [e]; norm_num [listed,hy,hz,bias]
  have j : chance (opposite s) (u 3) = 1/2 := by rw [e]; norm_num [listed,hy]
  refine ⟨hy,i,j,?_⟩
  intro g
  rw [g,j] at i
  norm_num at i

end Seeker.Certain316
