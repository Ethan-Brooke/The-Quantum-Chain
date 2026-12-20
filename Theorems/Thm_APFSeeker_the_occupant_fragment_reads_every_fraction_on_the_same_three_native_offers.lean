/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_the_occupant_fragment_reads_every_fraction_on_the_same_three_native_offers
title: The actual occupant fragment reads the whole range of fractions and agrees on positive support with the fixed native words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: The actual occupant fragment reads the whole range of fractions and agrees on positive support with the fixed native words. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_has_one_protected_question_and_two_distinct_swappable_endings_at_three_keys
import Theorems.Thm_APFSeeker_an_exchange_before_and_after_the_test_matches_its_opposite_on_the_entire_paid_domain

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

theorem actualReadings (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {a : ℝ} (lo : 0 < a) (hi : a < 1) :
    let t := after 0 s
    let F := occupantFragment 2
    ∃ (d : OccMs 2) (m : OccMs 2) (hd : d.1 = 2) (hm : m.1 = 3),
      let D := fun i : Fin 2 => d.2.1 (Fin.cast hd.symm i)
      let M := fun i : Fin 3 => m.2.1 (Fin.cast hm.symm i)
      D 0 = M 0 ∧ (D 1).1 = (M 1).1 + (M 2).1 ∧
      F.weight (received s) (D 0) = 1/2 ∧ F.weight (received s) (D 1) = 1/2 ∧
      F.weight (received s) (M 0) = 1/2 ∧ F.weight (received s) (M 1) = a/2 ∧
      F.weight (received s) (M 2) = (1-a)/2 ∧
      (∀ i, remaining C x w ⟨gTwo,coarse t i⟩ ↔ 0 < F.weight (received s) (D i)) ∧
      (∀ i, remaining C x w ⟨gTwo,fine t i⟩ ↔ 0 < F.weight (received s) (M i)) ∧
      (F.weight (received s) (M 1) = F.weight (received s) (M 2) ↔ a = 1/2) := by
  intro t F
  obtain ⟨⟨⟨d,hd,dd⟩,dpos⟩,⟨⟨m,hm,mm⟩,mpos⟩,_,eq,sum⟩ :=
    splitSupport hc p (turnPaid p 0) lo hi
  refine ⟨d,m,hd,hm,?_⟩
  intro D M
  have u (i : Fin 2) : F.weight (received s) (D i) = chance s (two t i) :=
    (identifies s (D i)).trans (congrArg (chance s) (dd i))
  have v (i : Fin 3) : F.weight (received s) (M i) = chance s (threeWay t a i) :=
    (identifies s (M i)).trans (congrArg (chance s) (mm i))
  have half : chance s (screen t) = 1/2 := (signature hc p l r).1
  have first := (weights s t a).1
  rw [half] at first
  have same : D 0 = M 0 := Subtype.ext ((dd 0).trans (eq.trans (mm 0).symm))
  have div : (D 1).1 = (M 1).1 + (M 2).1 :=
    (dd 1).trans (sum.trans (congrArg₂ (· + ·) (mm 1).symm (mm 2).symm))
  have value : F.weight (received s) (M 0) = 1/2 := by
    rw [v,first]
    norm_num
  refine ⟨same,div,by rw [same]; exact value,(u 1).trans half,value,?_,?_,?_,?_,?_⟩
  · rw [v,(weights s t a).2.1,half]
    ring
  · rw [v,(weights s t a).2.2,half]
    ring
  · intro i
    rw [u]
    exact dpos i
  · intro i
    rw [v]
    exact mpos i
  · rw [v,v]
    exact (balanced s t half a).1

end Seeker.Refine314
