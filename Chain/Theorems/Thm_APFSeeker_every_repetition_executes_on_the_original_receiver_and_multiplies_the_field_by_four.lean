/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_every_repetition_executes_on_the_original_receiver_and_multiplies_the_field_by_four
title: Each native repetition multiplies the launch field by four with the same book and memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: Each native repetition multiplies the launch field by four with the same book and memory. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRepetitionOfTheSameTwoPaidProjectionsAtTheSixthAddress

set_option autoImplicit false

namespace Seeker.Shared202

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
open Seeker.Clock200 Seeker.Flanks201

open APFOne.CornerScalar (state joint num)
open APFOne.FieldContinuation (terminal)

theorem gainNE (n : ℕ) : gain n ≠ (0,0) := by
  intro h
  have e : (4 : ℤ)^n = 0 := congrArg Prod.fst h
  exact (by positivity : (0 : ℤ) < 4^n).ne' e

theorem scaleTerminal (n : ℕ) {g h : Ctx} (w : Word Fr g h) (x : St g) :
    terminal w (state (gain n) x) = state (gain n) (terminal w x) := by
  induction w with
  | nil => rfl
  | cons f t ih =>
    simp only [terminal,scaleAct]
    exact ih _

theorem liftRun (n : ℕ) {g h : Ctx} (w : Word Fr g h)
    {x : St g} {y : St h} (e : Executes step w x y) :
    Executes step w (state (gain n) x) (state (gain n) y) := by
  obtain ⟨z,k⟩ := (CornerScalar.word _ (gainNE n) w x).mpr ⟨y,e⟩
  have a := Seeker.Pair083.reached83 w k
  rw [scaleTerminal,Seeker.Pair083.reached83 w e] at a
  rw [a]
  exact k

theorem zeroScale (x : Room) : state (gain 0) x = x := by
  have a : CornerScalar.field (gain 0) x.1.2 = x.1.2 := by
    funext p q
    simp [CornerScalar.field,gain,joint,num,TwoWays.cmul]
  unfold state
  rw [a]

theorem plusScale (n : ℕ) :
    state (gain (n+1)) (carry other prepared) = state (gain n) ready := by
  have a : CornerScalar.field (gain (n+1)) prepared = CornerScalar.field (gain n) again := by
    unfold prepared again seed
    rw [← CornerScalar.localized,← CornerScalar.localized]
    congr 1
    ext <;> simp [joint,num,atom,gain,TwoWays.cmul,pow_succ]
    ring
  exact Prod.ext (Prod.ext rfl a) rfl

theorem cycleRun : Executes step renew (carry other prepared) ready := by
  have bit : Function.update other.1.1 fifthKey true = other.1.1 := by
    funext k
    by_cases a : k = fifthKey
    · rw [a,Function.update_self,paidP]
    exact Function.update_of_ne a ..
  have firstRun : Executes step fifthWay (carry other prepared) other := by
    have g := runFifth (carry other prepared) rfl
    change Executes step fifthWay (carry other prepared)
      ((Function.update other.1.1 fifthKey true,extraField),other.2) at g
    rw [bit] at g
    exact g
  have p := (executes_append step _ _ _ _).mpr ⟨other,firstRun,realDifference.1⟩
  exact (executes_append step _ (.single (writer hub)) _ _).mpr
    ⟨otherEnd,p,ready,reloaded,rfl⟩

theorem stages {s : Bool} (e : Executes step Coupling.trial (launch s) s0) (n : ℕ) :
    Executes step (stage n) (launch s) (state (gain n) ready) := by
  induction n with
  | zero => rw [zeroScale]; exact initial e
  | succ n ih =>
    have h := liftRun (n+1) renew cycleRun
    rw [plusScale] at h
    exact (executes_append step _ _ _ _).mpr ⟨_,ih,h⟩

theorem pass (n : ℕ) (b : Bool) :
    Executes step (passage b) (state (gain n) ready) (finalRoom n) := by
  have k := (executes_append step _ _ _ _).mpr ⟨flank b,flight b,reads b⟩
  exact liftRun n _ ((executes_append step _ _ _ _).mpr ⟨flank b,k,merge b⟩)

end Seeker.Shared202
