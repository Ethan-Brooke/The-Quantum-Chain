/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_the_same_positive_mark_guard_can_precede_either_return_even_when_both_knocks_are_available
title: Both field results are compatible with a fixed positive mark test and the separate original joining sequence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: Both field results are compatible with a fixed positive mark test and the separate original joining sequence. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_guarded_and_unguarded_routes_keep_the_exact_address_unions_before_the_common_writer

set_option autoImplicit false

namespace Seeker.Route208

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
open Seeker.Mass207
open Seeker.Contact (Memory)

open APFOne.DiracWalk Matrix

theorem matching (t g : Bool) : permitted (phasePair t) g = true ↔ t = g := by
  cases t <;> cases g <;> decide +kernel

theorem withSameTest (a : Pair) (g : Bool) (h : permitted a g = true)
    (b : Option Bool) :
    Executes step ((ask g).append ((pass b).append combine))
      (prepared a source) (prepared a (finishAt (near b))) ∧
    Executes step (ask g) (prepared a (finishAt (near b))) (prepared a (finishAt (near b))) := by
  exact ⟨(executes_append step _ _ _ _).mpr
    ⟨_,(offered a _ _ _).mpr ⟨h,rfl⟩,(executes_append step _ _ _ _).mpr
      ⟨_,allRoutes a b,holdReturn a b⟩⟩,
    (offered a _ _ _).mpr ⟨h,rfl⟩⟩

theorem bookAtReturn (a : Pair) (b d : Option Bool) :
    (prepared a (finishAt (near b))).1.1 = (prepared a (finishAt (near d))).1.1 ∧
    (prepared a (finishAt (near b))).2 = (prepared a (finishAt (near d))).2 ∧
    (prepared a (finishAt (near b))).1.2 hub hub = answerAt (near b) :=
  ⟨rfl,rfl,(returnedSquare b).1⟩

theorem separateResults (a : Pair) (i : Bool) :
    (prepared a (finishAt (near none))).1.2 ≠
      (prepared a (finishAt (near (some i)))).1.2 := by
  have y := (bookAtReturn a none none).2.2
  have z := (bookAtReturn a (some i) none).2.2
  intro e
  have ne : answerAt (near none) ≠ answerAt (near (some i)) := by
    cases i <;> decide +kernel
  exact ne (y.symm.trans ((congrFun (congrFun e hub) hub).trans z))

theorem afterKnocks (C : NNReal) (hr : Respects C) {s : Bool}
    (r : Executes step Coupling.trial (launch s) s0) (a : Pair) (b : Option Bool) :
    let y := prepared a (arrival b)
    let z := struck a (finishAt (near b))
    Executes step (nativeWord 0) y (after 0 y) ∧
    Executes step (nativeWord 1) (after 0 y) (both y) ∧
    Executes step combine (both y) z ∧
    charged C s (withKnocks a b) z throughKeys 8 ∧
    (∀ p, src p → servedAt C hr p (after 0 y) ∧ servedAt C hr p (both y) ∧
      servedAt C hr p z) ∧
    z.1 = (prepared a (finishAt (near b))).1 ∧
    (∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      (square z.1.2 = (c : ℂ) • (free freq *ᵥ hands y) + (d : ℂ) • hands (both y) ↔
        a = (1,2) ∧ c = 64 ∧ d = (near b : ℝ))) := by
  obtain ⟨_,f,g,_⟩ := intervenes a (arrival b)
  have j : Executes step (bothWord (unguarded a b)) (launch s) (struck a (arrival b)) :=
    (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,routeEnd r a b,f⟩,g⟩
  have u : Executes step (withKnocks a b) (launch s) (struck a (finishAt (near b))) :=
    (executes_append step _ _ _ _).mpr ⟨_,j,gather a b⟩
  refine ⟨f,g,gather a b,account C s _ _ _ _ u (basicPrices a false b).2.2.2.2
    (by simpa using (throughCost b).2),?_,rfl,uniquePositive a b⟩
  intro p m
  obtain ⟨_,_,_,t,v,w,_⟩ := atEveryCut C hr a b p m
  exact ⟨t,v,w⟩

end Seeker.Route208
