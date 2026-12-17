/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_three_clock_phases_have_disjoint_spatial_parities_and_no_home_has_a_home_next_door
title: A move advances the clock parity and no immediate neighbor has the same parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: A move advances the clock parity and no immediate neighbor has the same parity. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRelativeParityOfAPlaceAtEachClockAndWhatThePairBookCanHold

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

theorem center (o : V3) : layer o 0 o := by simp [layer]

theorem unique {o p : V3} {k j : Fin 3} (h : layer o k p) (d : layer o j p) :
    k = j := by
  unfold layer at *
  split_ifs at * <;> omega

theorem stepAhead {o : V3} (k : Fin 3) (p : V3) :
    layer o k (ahead (k+1) p) → layer o (k+1) p := by
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with rfl|rfl|rfl
  · rw [show (0 : Fin 3)+1 = 1 by decide]
    simp [ahead,layer]
    omega
  · rw [show (1 : Fin 3)+1 = 2 by decide]
    simp [ahead,layer]
    omega
  · rw [show (2 : Fin 3)+1 = 0 by decide]
    simp [ahead,layer]
    omega

theorem stepBehind {o : V3} (k : Fin 3) (p : V3) :
    layer o k (behind (k+1) p) → layer o (k+1) p := by
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with rfl|rfl|rfl
  · rw [show (0 : Fin 3)+1 = 1 by decide]
    simp [behind,layer]
    omega
  · rw [show (1 : Fin 3)+1 = 2 by decide]
    simp [behind,layer]
    omega
  · rw [show (2 : Fin 3)+1 = 0 by decide]
    simp [behind,layer]
    omega

theorem apart {o p : V3} {k : Fin 3} (h : layer o k p) (j : Fin 3) :
    ¬ layer o k (behind j p) ∧ ¬ layer o k (ahead j p) := by
  fin_cases j <;> simp [behind,ahead,layer] at * <;> omega

theorem possibleAxis {o p : V3} {k : Fin 3} (h : layer o k p)
    (made : layer o 0 p) : k + 1 = 1 := by rw [unique h made,zero_add]

end Seeker.Clock200
