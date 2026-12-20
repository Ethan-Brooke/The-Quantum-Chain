/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_original_unit_fragment_reads_the_receiver_history_and_its_positive_screen_is_the_fixed_native_test
title: The charged history supplies the original unit fragment and the relative wire matches the support of its complementary effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The charged history supplies the original unit fragment and the relative wire matches the support of its complementary effect. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheUnitStateOfAReachedPairAndTheOldKeySupportCondition
import Theorems.Thm_APFSeeker_the_dark_complement_reads_the_squared_cross_difference_of_the_two_unit_pairs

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

theorem identifies (s : Room) (e : OccEf 2) :
    (occupantFragment 2).weight (received s) e = chance s e.1 :=
  halved s _

theorem factors {C : NNReal} {x y s t : Room} {w v : Word Fr gTwo gTwo}
    (e : remaining C x w = remaining C y v)
    (a : Executes step w x s) (b : Executes step v y t)
    (ad : InClass C gTwo x ⟨gTwo,w⟩) (bd : InClass C gTwo y ⟨gTwo,v⟩)
    (ka : keys ⊆ charge w) (kb : keys ⊆ charge v) :
    received s = received t := by
  apply Subtype.ext
  change unitPair s = unitPair t
  have z := contexts (allCells e a b ad bd ka kb)
  unfold unitPair
  rw [ringNumber (s := s) (t := t) z]

theorem actualScreen (r : Room) : ∃ e : OccEf 2, e.1 = screen r :=
  available (by decide) (flipValid (rayData (received r)).2.2.1)

theorem determinant (r s : Room) :
    chance s (screen r) = Complex.normSq
      ((GaussianInt.toComplex (component (patternOf r).1 * component (patternOf s).2) -
        GaussianInt.toComplex (component (patternOf r).2 * component (patternOf s).1)) / 4) := by
  rw [← halved]
  change state (received s).1 (1-ray (received r)) = _
  rw [crossScore]
  congr 1
  simp only [received,element,patternOf,map_mul]
  ring

theorem lit (r s : Room) :
    0 < chance s (screen r) ↔ differs (patternOf r) (patternOf s) = true := by
  rw [determinant,differs,decide_eq_true_eq]
  rw [lt_iff_le_and_ne,and_iff_right (Complex.normSq_nonneg _),ne_comm,
    Ne,Complex.normSq_eq_zero,div_eq_zero_iff,or_iff_left (by norm_num : (4:ℂ) ≠ 0),
    sub_eq_zero,GaussianInt.toComplex_injective.eq_iff]

end Seeker.Odds313
