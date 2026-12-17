/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_the_two_actual_knocks_leave_the_grid_alone_and_have_the_same_mark_trace_on_any_input
title: The two knocks execute before the writer on any supplied grid and determine one common product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The two knocks execute before the writer on any supplied grid and determine one common product. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_knocks_on_one_held_ring_produce_the_opposed_product_of_the_native_numbers

set_option autoImplicit false

namespace Seeker.Raw243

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
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

theorem secondRun (k : Fin 2) (s t : Room)
    (e : Executes step (sample k) s t) (c : charge (sample k) ⊆ keys)
    (eq : t.1 = s.1) (h : ∀ j, held (context89 t.2 j)) :
    Executes step (twice k) s (Knock132.after k t) ∧ charge (twice k) ⊆ keys ∧
    (Knock132.after k t).1 = s.1 ∧ (∀ j, held (context89 (Knock132.after k t).2 j)) := by
  refine ⟨(executes_append step (sample k) (Knock132.nativeWord k) s (Knock132.after k t)).mpr
    ⟨t,e,Knock132.nativeRuns k t⟩,?_,eq,Knock132.heldAfter k t.2 h⟩
  rw [twice,charge_append]
  exact Finset.union_subset c (Knock132.nativeCost k)

theorem runTwice (k : Fin 2) (s : Room) :
    Executes step (twice k) s (twiceAt k s) ∧ charge (twice k) ⊆ keys ∧
    (twiceAt k s).1 = s.1 ∧ (∀ j, held (context89 (twiceAt k s).2 j)) :=
  secondRun k s (sampled k s) (before k s).1 (before k s).2.1
    (before k s).2.2.1 (before k s).2.2.2.2.1

theorem settledNumbers (k : Fin 2) (t : Room) (h : ∀ j, held (context89 t.2 j)) :
    let n := native t.2
    let p := pairOf n (native (Knock132.after k t).2)
    let q := pairOf n (native (Knock132.after k (Knock132.after k t)).2)
    ¬ opposed p ∧ opposed q ∧ alive q :=
  nativeTrace k t.2 h

theorem realPair (k : Fin 2) (s : Room) :
    let n := native (Return.settled s).2
    let p := pairOf n (native (sampled k s).2)
    let q := pairOf n (native (twiceAt k s).2)
    ¬ opposed p ∧ opposed q ∧ alive q :=
  settledNumbers k (Return.settled s) (before k s).2.2.2.1

theorem sameProduct (k : Fin 2) (s t : Room) (h : s.2 = t.2) :
    pairOf (native (Return.settled s).2) (native (twiceAt k s).2) =
    pairOf (native (Return.settled t).2) (native (twiceAt k t).2) := by
  have b : (twiceAt k s).2 = (twiceAt k t).2 :=
    (First224.separate (twice k) (runTwice k s).1 (runTwice k t).1).1 h
  exact congrArg₂ pairOf (congrArg native (equalMarks k s t h).1) (congrArg native b)

theorem backAtInput (k : Fin 2) (s : Room) (h : s.2 = named83) :
    Executes step ((twice k).append reset) s s ∧ charge ((twice k).append reset) ⊆ keys := by
  have a := runTwice k s
  have b := resetRun (twiceAt k s)
  have e : ((twiceAt k s).1,named83) = s := Prod.ext a.2.2.1 h.symm
  refine ⟨(executes_append step _ _ _ _).mpr ⟨twiceAt k s,a.1,?_⟩,?_⟩
  · exact Eq.mp (congrArg (fun u : Room => Executes step reset (twiceAt k s) u) e) b.1
  · rw [charge_append]
    exact Finset.union_subset a.2.1 b.2

end Seeker.Raw243
