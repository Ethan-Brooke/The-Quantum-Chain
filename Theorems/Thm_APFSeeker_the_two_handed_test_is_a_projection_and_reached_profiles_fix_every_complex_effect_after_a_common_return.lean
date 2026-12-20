/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_two_handed_test_is_a_projection_and_reached_profiles_fix_every_complex_effect_after_a_common_return
title: The complex test is a projection and all complex readings at a common paid return agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: The complex test is a projection and all complex readings at a common paid return agree. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheNormalizedTwoRingReadingAndTheTwoOppositeQuarterTurnTests

set_option autoImplicit false

namespace Seeker.Prediction312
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

theorem projection : phaseTestᴴ = phaseTest ∧ phaseTest * phaseTest = phaseTest := by
  have a : tableᴴ = table := by decide
  have b : table * table = table + table := by decide
  let L := table.map GaussianInt.toComplex
  have herm : Lᴴ = L := by
    ext i j : 1
    change star (GaussianInt.toComplex (table j i)) = GaussianInt.toComplex (table i j)
    exact (GaussianInt.toComplex_star (table j i)).symm.trans
      (congrArg GaussianInt.toComplex
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M i j) a))
  have dbl : L * L = L + L := by
    ext i j : 1
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => GaussianInt.toComplex (M i j)) b
    simpa [L,Matrix.mul_apply] using e
  change ((1/2 : ℝ) • L)ᴴ = _ ∧ ((1/2 : ℝ) • L) * ((1/2 : ℝ) • L) = (1/2 : ℝ) • L
  constructor
  · rw [conjTranspose_smul,herm,star_trivial]
    rfl
  · rw [Matrix.smul_mul, Matrix.mul_smul,dbl,← two_smul ℝ L,smul_smul,smul_smul]
    norm_num

theorem positive : phaseTest.PosSemidef ∧ (1 - phaseTest).PosSemidef := by
  obtain ⟨a,b⟩ := projection
  have h := posSemidef_conjTranspose_mul_self phaseTest
  have k := posSemidef_conjTranspose_mul_self (1 - phaseTest)
  rw [a,b] at h
  rw [conjTranspose_sub,conjTranspose_one,a,sub_mul,one_mul,mul_sub,mul_one,b,sub_self,sub_zero] at k
  exact ⟨h,k⟩

theorem mass (s : Room) : state (toCN (num s.2)) 1 = 4 := by
  have m := readZ_cast (num s.2) 1
  have lift : (1 : Matrix (Fin 2) (Fin 2) GaussianInt).map GaussianInt.toComplex = 1 := by
    ext i j : 1
    simp [Matrix.one_apply,apply_ite]
  rw [lift] at m
  change (readZ (num s.2) 1 : ℝ) = state (toCN (num s.2)) 1 at m
  rw [← m,readZ,scoreZ,one_mulVec,dotProduct,Fin.sum_univ_two,Pi.star_apply,
    Pi.star_apply,singleSize,singleSize]
  norm_num

theorem complexReturn {C : NNReal} {x y s t : Room} {w v : Word Fr gTwo gTwo}
    (e : remaining C x w = remaining C y v)
    (a : Executes step w x s) (b : Executes step v y t)
    (ad : InClass C gTwo x ⟨gTwo,w⟩) (bd : InClass C gTwo y ⟨gTwo,v⟩)
    (ka : keys ⊆ charge w) (kb : keys ⊆ charge v) :
    chance s = chance t := by
  have z := contexts (allCells e a b ad bd ka kb)
  unfold chance
  rw [ringNumber (s := s) (t := t) z]

end Seeker.Prediction312
