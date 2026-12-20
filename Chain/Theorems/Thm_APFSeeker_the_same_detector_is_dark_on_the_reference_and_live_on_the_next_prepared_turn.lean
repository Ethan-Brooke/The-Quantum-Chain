/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_same_detector_is_dark_on_the_reference_and_live_on_the_next_prepared_turn
title: The same old-key detector is impossible at the reference and live at a half-weight outcome after one knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The same old-key detector is impossible at the reference and live at a half-weight outcome after one knock. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_key_feasibility_condition_is_equivalent_to_the_complete_unit_fragment_law

set_option autoImplicit false

namespace Seeker.Odds313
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

theorem oneTurn (s : Room) (h : ∀ i, held (context89 s.2 i))
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    chance (after 0 s) (screen s) = 1/2 := by
  have a : component (patternOf s).1 * component (patternOf (after 0 s)).2 -
      component (patternOf s).2 * component (patternOf (after 0 s)).1 = ⟨2,2⟩ := by
    simp only [patternOf,signTurn s h 0,signOther s 0 1 (by decide),l,r]
    decide
  rw [determinant,← map_sub,a]
  have b : GaussianInt.toComplex ⟨2,2⟩ = 2 + 2 * Complex.I := by
    apply Complex.ext
    · rw [GaussianInt.re_toComplex]
      norm_num
    · rw [GaussianInt.im_toComplex]
      norm_num
  rw [b,map_div₀]
  norm_num [Complex.normSq_apply]

theorem twoCuts {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let k := w.append (nativeWord 0)
    let offer := detector (patternOf s)
    paid C hr x k t ∧ chance s (screen s) = 0 ∧ chance t (screen s) = 1/2 ∧
    (¬ ∃ y, Executes step offer s y) ∧
    Persistence307.paid C hr x (k.append offer) (detected (patternOf s) t) ∧
    small (chance t) ∧ ¬ possible C x w (chance t) := by
  intro t k offer
  have a := turnPaid p 0
  have eq : chance t (screen s) = 1/2 := oneTurn s p.2.2.1.2.2 l r
  have pos : 0 < chance t (screen s) := by rw [eq]; norm_num
  have go := (native hc a s).mpr pos
  have dark : chance s (screen s) = 0 :=
    (halved s (screen s)).symm.trans (compatible (received s)).2
  refine ⟨a,dark,eq,excluded hc p,((paidTest hc a _).2.2.2.1 go).1,
    (uniqueReading hc a).1,?_⟩
  intro other
  have b := (native hc p s).mp (other s pos)
  exact lt_irrefl _ (dark ▸ b : (0 : ℝ) < 0)

end Seeker.Odds313
