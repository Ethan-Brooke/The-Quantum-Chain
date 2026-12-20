/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_a_binary_effect_is_fixed_by_its_two_excluded_preparations
title: An effect and its complement vanishing on their opposite prepared directions determine the full matrices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: An effect and its complement vanishing on their opposite prepared directions determine the full matrices. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ACopyAndKnocksAfterAReceiverTest

set_option autoImplicit false

namespace Seeker.Serial315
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

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem kills {n : ℕ} {A : Mx n} (p : valid A) (r : OccSt n)
    (h : state r.1 A = 0) : A * ray r = 0 := by
  have b := (p.1.conjTranspose_mul_mul_same (1-A)).add (p.2.conjTranspose_mul_mul_same A)
  rw [conjTranspose_sub,conjTranspose_one,p.1.1.eq,sub_mul,one_mul,mul_sub,mul_one,
    mul_sub,mul_one,sub_mul] at b
  have t : (A - Aᴴ * A).PosSemidef := by
    rw [p.1.1.eq]
    convert b using 1
    abel
  have d := t.dotProduct_mulVec_nonneg r.1
  rw [sub_mulVec,dotProduct_sub,← realScore _ p.1,h,Complex.ofReal_zero,
    sub_nonneg] at d
  have e := le_antisymm d ((posSemidef_conjTranspose_mul_self A).dotProduct_mulVec_nonneg r.1)
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star,
    dotProduct_star_self_eq_zero] at e
  rw [ray,mul_vecMulVec,e]
  ext i j : 1
  simp

theorem forcedMatrix (p : paid C hr x w s) {A : Mx 2} (a : valid A)
    (dark : chance s A = 0) (other : chance (opposite s) (1-A) = 0) :
    A = screen s := by
  have eq : ray (received (opposite s)) = screen s := by
    have t := oppositeEffect p
    unfold screen at t
    rw [sub_sub_cancel] at t
    unfold screen
    rw [← t,sub_sub_cancel]
  have d := kills a (received s) ((halved s A).trans dark)
  have f := kills (flipValid a) (received (opposite s)) ((halved _ _).trans other)
  rw [eq,sub_mul,one_mul,screen,mul_sub,mul_one,d,sub_zero] at f
  exact (sub_eq_zero.mp f).symm

end Seeker.Serial315
