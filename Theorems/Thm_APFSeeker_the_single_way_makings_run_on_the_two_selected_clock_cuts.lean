/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_the_single_way_makings_run_on_the_two_selected_clock_cuts
title: One actual way making at the selected cut succeeds in each of the four histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: One actual way making at the selected cut succeeds in each of the four histories. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourSingleWayMakesDuringTheSameNineTicksAndTheClosingLap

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

theorem earlyRun (x : Room) (e : x.1.2 = prepared) (p : V3)
    (h : TwoWays.secondOpen false (move 2 prepared hub p)) :
    Executes step (early p) x (updated x (TiedGrid.wayRec false (0,2) p false) (dawn p)) := by
  let v : St atTwo := ((x.1.1,move 2 prepared),x.2)
  have pre : Executes step short x v := by
    have z : Executes step short x ((x.1.1,move 2 x.1.2),x.2) :=
      ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
    rw [e] at z
    exact z
  have guard : runs (.grid _ (.mk (0,2) false p false)) v := ⟨hub,h⟩
  exact (executes_append step short _ _ _).mpr ⟨_,pre,_,⟨guard,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem lateRun (x : Room) (e : x.1.2 = prepared) (p : V3) (s : Bool)
    (h : TwoWays.secondOpen s (move 6 prepared hub p)) :
    Executes step (late p s) x (updated x (TiedGrid.wayRec false (0,0) p s) (dusk p s)) := by
  let v : Room := carry x (move 6 prepared)
  have pre : Executes step Coupling.motion x v := by
    have z : Executes step Coupling.motion x (carry x (move 6 x.1.2)) :=
      ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
        _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
    rw [e] at z
    exact z
  have guard : runs (.grid _ (.mk (0,0) false p s)) v := ⟨hub,h⟩
  exact (executes_append step Coupling.motion _ _ _).mpr ⟨_,pre,_,⟨guard,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem runRoute (a b : Bool) (x : Room) (e : x.1.2 = prepared) :
    Executes step (route a b) x (updated x (addr a b) (offered a b)) := by
  cases a <;> cases b
  · apply lateRun x e (place false false) true
    unfold TwoWays.secondOpen
    left
    exact Or.inr (by decide +kernel)
  · apply earlyRun x e (place false true)
    unfold TwoWays.secondOpen
    left
    exact Or.inr (by decide +kernel)
  · apply earlyRun x e (place true false)
    unfold TwoWays.secondOpen
    left
    exact Or.inl (by decide +kernel)
  · apply lateRun x e (place true true) false
    unfold TwoWays.secondOpen
    left
    exact Or.inr (by decide +kernel)

theorem nineTicks (a b : Bool) : noFirst (route a b) ∧ ticks (route a b) = 9 := by
  cases a <;> cases b <;> change (True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧ (9 : ℕ) = 9 <;> decide

end Seeker.Flanks201
