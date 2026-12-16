/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_one_fixed_momentum_and_the_executed_knock_supply_the_two_directions_of_the_same_return
title: The two directions match separately on one setting and a first ring change destroys every fit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: The two directions match separately on one setting and a first ring change destroys every fit. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_native_rings_are_prepared_and_knocked_at_the_same_arrival_on_the_old_keys
import Theorems.Thm_APFSeeker_each_returned_coefficient_is_fixed_by_the_diagonal_and_crossed_entries_of_one_field

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem actualHands (s : Room) (a : Pair) :
    hands (prepared a s) =
      split (outputA (vector a)) (Complex.I • outputB (vector a)) := by
  rw [hands,chart,readAt _ _ (setPair a s).1]

theorem moving (s : Room) (a : Pair) :
    free freq *ᵥ hands (prepared a s) =
      split ![-((vector a).y : ℂ), ((vector a).r : ℂ)]
        ![Complex.I * (vector a).z,-Complex.I * (vector a).x] := by
  rw [freq,yStep.2,actualHands,alphaM,Matrix.neg_mulVec,Matrix.smul_mulVec,fromBlocks_mulVec]
  funext j
  rcases j with j|j <;> fin_cases j <;>
    simp [Function.comp_def,split,outputA,outputB,gY,← mul_assoc] <;>
    simp [mul_comm] <;> simp [← mul_assoc]

theorem hitting (s : Room) (a : Pair) :
    hands (struck a s) =
      split ![-((vector a).x : ℂ), -((vector a).z : ℂ)]
        ![Complex.I * (vector a).r, Complex.I * (vector a).y] := by
  rw [struck,join _ _ (setPair a s).1,actualHands,betaM,fromBlocks_mulVec]
  funext j
  rcases j with j|j <;> fin_cases j <;>
    simp [Function.comp_def,split,outputA,outputB,Matrix.neg_mulVec,← mul_assoc]

theorem directions (s : Room) (c d : ℂ) :
    c • (free freq *ᵥ hands (prepared (1,2) s)) + d • hands (struck (1,2) s) =
    answer c d := by
  have q : vector (1,2) = ⟨-1,-1,1,-1⟩ := by decide +kernel
  rw [moving,hitting,q]
  funext j
  rcases j with j|j <;> fin_cases j <;> simp [split,answer] <;> ring

theorem fit (b : Option Bool) (c d : ℂ) :
    square (struck (1,2) (finishAt (near b))).1.2 =
      c • (free freq *ᵥ hands (prepared (1,2) (arrival b))) +
      d • hands (struck (1,2) (arrival b)) ↔
    c = 64 ∧ d = (near b : ℂ) := by
  rw [directions]
  change square (finishAt (near b)).1.2 = answer c d ↔ _
  have r := uniqueArrival b c d
  rw [(fixedLeft b).1,(fixedLeft b).2.1] at r
  simpa only [Int.cast_neg,Int.cast_ofNat,neg_neg] using r

theorem impossible (b : Option Bool) (c d : ℂ) :
    square (struck (2,2) (finishAt (near b))).1.2 ≠
      c • (free freq *ᵥ hands (prepared (2,2) (arrival b))) +
      d • hands (struck (2,2) (arrival b)) := by
  have q : vector (2,2) = ⟨1,-1,1,-1⟩ := by decide +kernel
  have e := (fit b 64 (near b)).mpr ⟨rfl,rfl⟩
  rw [directions] at e
  change square (finishAt (near b)).1.2 = _ at e
  change square (finishAt (near b)).1.2 ≠ _
  rw [e,moving,hitting,q]
  intro eq
  have i := congrFun eq (.inr 0)
  have j := congrFun eq (.inr 1)
  have l := congrFun eq (.inl 0)
  have r := congrFun eq (.inl 1)
  simp [split,answer] at i j l r
  have z : c = 0 := by linear_combination (l-r)/2
  subst c
  have v : Complex.I * (64 + (near b : ℂ)) = 0 := by
    linear_combination (j-i)/2
  have u := (mul_eq_zero.mp v).resolve_left Complex.I_ne_zero
  cases b <;> norm_num [near] at u

end Seeker.Mass207
