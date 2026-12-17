/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_two_knocks_on_one_held_ring_produce_the_opposed_product_of_the_native_numbers
title: The native two-modulator readings have a live opposed product after two knocks on one ring and fail it after one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The native two-modulator readings have a live opposed product after two knocks on one ring and fail it after one. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoModulatorNumberAcrossTwoOriginalKnocks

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

open APFOccupant.RingWords (knockAtCtx)

theorem readNative (m : Memory) :
    native m = headings (readD (context89 m 0)) (readD (context89 m 1)) := rfl

theorem unselected (k j : Fin 2) (m : Memory) (h : j ≠ k) :
    readD (context89 (Knock132.afterMem k m) j) = readD (context89 m j) := by
  rw [Knock132.contextAction,knockAtCtx,Function.update_of_ne h]

theorem twiceSelected (k : Fin 2) (m : Memory) (h : ∀ j, held (context89 m j)) :
    readD (context89 (Knock132.afterMem k (Knock132.afterMem k m)) k) =
    rev (readD (context89 m k)) := by
  rw [actualTurn _ _ (Knock132.heldAfter k m h k),actualTurn k m (h k)]
  rfl

theorem nativeTrace (k : Fin 2) (m : Memory) (h : ∀ j, held (context89 m j)) :
    let n := native m
    let t := Knock132.afterMem k m
    let p := pairOf n (native t)
    let q := pairOf n (native (Knock132.afterMem k t))
    ¬ opposed p ∧ opposed q ∧ alive q := by
  dsimp only
  rw [readNative,readNative,readNative]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [twiceSelected 0 m h,actualTurn 0 m (h 0),unselected 0 1 (Knock132.afterMem 0 m) (by decide),
        unselected 0 1 m (by decide)]
    generalize readD (context89 m 0) = x
    generalize readD (context89 m 1) = y
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [opposed,alive,headings,pairOf,TwoWays.cmul,signZ,J,rev]
  · rw [twiceSelected 1 m h,actualTurn 1 m (h 1),unselected 1 0 (Knock132.afterMem 1 m) (by decide),
        unselected 1 0 m (by decide)]
    generalize readD (context89 m 0) = x
    generalize readD (context89 m 1) = y
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [opposed,alive,headings,pairOf,TwoWays.cmul,signZ,J,rev]

end Seeker.Raw243
