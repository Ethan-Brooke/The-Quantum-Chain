/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_the_shifted_two_knock_window_runs_on_the_original_trial_and_keeps_the_same_grid
title: One preliminary knock changes the two-number window while leaving the field and the three-key budget intact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: One preliminary knock changes the two-number window while leaving the field and the three-key budget intact. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_common_grid_can_load_the_two_actual_demands_even_with_different_routes
import Definitions.Def_APFSeeker_TheTwoWindowsAndTheSingleWayProbes

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

open Seeker.Knock132 (afterMem)

theorem extraStep (s t : Room) (e : Executes step (twice 0) s t)
    (c : charge (twice 0) ⊆ keys) (eq : t.1 = s.1)
    (h : ∀ j, held (context89 t.2 j)) :
    Executes step shifted s (Knock132.after 0 t) ∧ charge shifted ⊆ keys ∧
    (Knock132.after 0 t).1 = s.1 ∧ (∀ j, held (context89 (Knock132.after 0 t).2 j)) := by
  refine ⟨(executes_append step (twice 0) (Knock132.nativeWord 0) s (Knock132.after 0 t)).mpr
    ⟨t,e,Knock132.nativeRuns 0 t⟩,?_,eq,Knock132.heldAfter 0 t.2 h⟩
  rw [shifted,charge_append]
  exact Finset.union_subset c (Knock132.nativeCost 0)

theorem shiftRuns (s : Room) :
    Executes step shifted s (shiftedAt s) ∧ charge shifted ⊆ keys ∧
    (shiftedAt s).1 = s.1 ∧ (∀ j, held (context89 (shiftedAt s).2 j)) :=
  extraStep s (twiceAt 0 s) (runTwice 0 s).1 (runTwice 0 s).2.1
    (runTwice 0 s).2.2.1 (runTwice 0 s).2.2.2

theorem windows (s : Room) :
    let m := (Return.settled s).2
    let p := pairOf (native m) (native (twiceAt 0 s).2)
    let q := pairOf (native (sampled 0 s).2) (native (shiftedAt s).2)
    p = demand m ∧ q = demand (afterMem 0 m) ∧ light p ∧ light q ∧
    opposed p ∧ alive p ∧ opposed q ∧ alive q ∧ ¬relative p.1 q.1 := by
  have h := (before 0 s).2.2.2.1
  have t := Knock132.heldAfter 0 (Return.settled s).2 h
  have a := (nativeTrace 0 _ h).2
  have b := (nativeTrace 0 _ t).2
  exact ⟨rfl,rfl,allLive _ h,allLive _ t,a.1,a.2,b.1,b.2,changed _ h⟩

theorem resetAfter (s t : Room) (w : Word Fr gTwo gTwo) (h : s.2 = named83)
    (ex : Executes step w s t) (cost : charge w ⊆ keys) (e : t.1 = s.1) :
    Executes step (w.append reset) s s ∧ charge (w.append reset) ⊆ keys := by
  have b := resetRun t
  have eq : (t.1,named83) = s := Prod.ext e h.symm
  refine ⟨(executes_append step w reset s s).mpr ⟨t,ex,?_⟩,?_⟩
  · exact Eq.mp (congrArg (fun u : Room => Executes step reset t u) eq) b.1
  · rw [charge_append]
    exact Finset.union_subset cost b.2

theorem restoreShift (s : Room) (h : s.2 = named83) :
    Executes step (shifted.append reset) s s ∧ charge (shifted.append reset) ⊆ keys :=
  resetAfter s (shiftedAt s) shifted h (shiftRuns s).1 (shiftRuns s).2.1 (shiftRuns s).2.2.1

end Seeker.Loader244
