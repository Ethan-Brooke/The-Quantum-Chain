/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_the_unequal_turns_on_the_two_rows_relate_the_two_received_values_at_the_diagonal
title: At each aligned cut through nine second ticks a fixed reversible rule relates the two incoming rows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: At each aligned cut through nine second ticks a fixed reversible rule relates the two incoming rows. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoIncomingRowsAndTheCostOfChangingOneOfThem

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

open APFOne.CornerScalar (field joint num)

theorem multiply (n : ℕ) (z : ℤ × ℤ) (F : JField) :
    move n (field z F) = field z (move n F) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [move,move,ih,(CornerScalar.tick _ _ _).2]

theorem upper {F G : JField} (n : ℕ) (h : ∀ p q, (F p q).1 = (G p q).1) :
    ∀ p q, (move n F p q).1 = (move n G p q).1 := by
  induction n with
  | zero => exact h
  | succ m ih => intro p q; simp only [move,tickSecond,ih]

theorem lower {F G : JField} (n : ℕ) (h : ∀ p q, (F p q).2 = (G p q).2) :
    ∀ p q, (move n F p q).2 = (move n G p q).2 := by
  induction n with
  | zero => exact h
  | succ m ih => intro p q; simp only [move,tickSecond,ih]

theorem basis {m : ℕ} (bound : m ≤ 9) (align : phase m = 0) :
    linked (move m (seed (atom 1 0 1 0))) := by
  have casesM : m = 0 ∨ m = 3 ∨ m = 6 ∨ m = 9 := by
    interval_cases m <;> first | decide | revert align; decide
  rcases casesM with rfl|rfl|rfl|rfl <;> unfold linked <;> decide +kernel

theorem factor (m : ℕ) (bound : m ≤ 9) (align : phase m = 0) (a b c d : ℤ) :
    linked (move m (seed (atom a b c d))) := by
  let F := seed (atom 1 0 1 0)
  let G := seed (atom a b c d)
  have x : ∀ p q, (G p q).1 = (field (a,b) F p q).1 := by
    intro p q
    simp only [G,F,field,joint,seed,onlyAtJ]
    split <;> simp [num,TwoWays.cmul,atom,zeroJ]
  have y : ∀ p q, (G p q).2 = (field (c,d) F p q).2 := by
    intro p q
    simp only [G,F,field,joint,seed,onlyAtJ]
    split <;> simp [num,TwoWays.cmul,atom,zeroJ]
  have e : move m F hub north = tie (move m F hub site) := basis bound align
  change move m G hub north = tie (move m G hub site)
  apply Prod.ext
  · change (move m G hub north).1 = tilt (move m G hub site).1
    rw [upper m x,upper m x,multiply]
    simp only [field,e,tie,joint,num,TwoWays.cmul,tilt]
    ext <;> ring
  · change (move m G hub north).2 = back (move m G hub site).2
    rw [lower m y,lower m y,multiply]
    simp only [field,e,tie,joint,num,TwoWays.cmul,back]
    ext <;> ring

theorem fixedSide {F G : JField} (a : linked F) (b : linked G) :
    (F hub site = G hub site ↔ F hub north = G hub north) ∧
    (fromO F = fromO G ↔ fromN F = fromN G) := by
  have inv (z : Joint2) : (back (tie z).1,tilt (tie z).2) = z := by
    ext <;> simp [tie,tilt,back]
  constructor
  · rw [a,b]
    exact ⟨fun h => congrArg tie h,fun h => (inv _).symm.trans
      ((congrArg (fun t : Joint2 => (back t.1,tilt t.2)) h).trans (inv _))⟩
  · unfold fromO fromN
    rw [a,b]
    simp only [partO,partN,tie,tilt,back,Prod.mk.injEq]
    omega

end Seeker.Flanks201
