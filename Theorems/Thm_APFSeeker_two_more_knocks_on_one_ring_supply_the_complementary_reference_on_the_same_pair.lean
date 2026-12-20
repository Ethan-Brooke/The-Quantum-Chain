/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_two_more_knocks_on_one_ring_supply_the_complementary_reference_on_the_same_pair
title: The two-knock reference supplies exactly the complementary effect on every incoming pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: The two-knock reference supplies exactly the complementary effect on every incoming pair. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AnUnalteredReferenceAndTwoWaysOfContinuingItsAlternative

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

theorem diagonalValue (s : Room) (j : Fin 2) :
    unitPair s j * star (unitPair s j) = 1/2 := by
  have a : component (signAt s j) = num s.2 j := (parts s.2 j).symm
  have e := congrArg GaussianInt.toComplex (singleSize s j)
  rw [map_mul,GaussianInt.toComplex_star,map_ofNat] at e
  rw [element,a,star_div₀,star_ofNat,div_mul_div_comm,mul_comm _ (star _),Complex.star_def,e]
  norm_num

theorem oppositeEffect (p : paid C hr x w s) :
    screen (opposite s) = 1-screen s := by
  have a : unitPair (opposite s) 0 = -unitPair s 0 := by
    have e : ∀ z : Signs, component (spin (spin z)) = -component z := by decide
    rw [element,element,opposite,signTurn _ (turnPaid p 0).2.2.1.2.2,
      signTurn _ p.2.2.1.2.2,e,map_neg,neg_div]
  have b : unitPair (opposite s) 1 = unitPair s 1 := by
    rw [element,element,opposite,signOther _ 0 1 (by decide),signOther _ 0 1 (by decide)]
  rw [screen,screen,sub_sub_cancel]
  ext i j : 1
  change (1 : Mx 2) i j - unitPair (opposite s) i * star (unitPair (opposite s) j) =
    unitPair s i * star (unitPair s j)
  by_cases eq : i = j
  · subst j
    rw [one_apply_eq,diagonalValue,diagonalValue]
    norm_num
  · rw [one_apply_ne eq,zero_sub]
    fin_cases i <;> fin_cases j <;> first | exact (eq rfl).elim | simp [a,b]

theorem otherWeight (p : paid C hr x w s) (z : Room) :
    chance z (screen (opposite s)) = 1 - chance z (screen s) := by
  rw [oppositeEffect p,← halved,← halved,map_sub,sizeOne]

end Seeker.Refine314
