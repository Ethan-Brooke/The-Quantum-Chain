/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_two_sides_reload_the_same_nonzero_pair_at_home
title: Two native returns give the same nonzero joint at home before either choice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: Two native returns give the same nonzero joint at home before either choice. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoReturnsAndTheTwoPortsOfTheSharedFlight

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem column (p : V3) (v : TwoWays.Joint2) : ∀ q, q ≠ remote → ∀ r, pulse p v r q = zeroJ := by
  intro q h x
  simp [pulse,h]

theorem sixColumn {f : JField} (h : ∀ q, q ≠ remote → ∀ p, f p q = zeroJ) : (∀ q, q ≠ remote → ∀ p, six f p q = zeroJ) := by
  intro q e
  have keep (g : JField) (z : ∀ p, g p q = zeroJ) : ∀ p, lap g p q = zeroJ :=
    First224.tickOff _ q (First224.tickOff _ q (First224.tickOff g q z 1) 2) 0
  exact keep _ (keep _ (h q e))

theorem focus (f : JField) (p : V3) (a : Bool) (h : ∀ q, q ≠ remote → ∀ p, f p q = zeroJ) :
    madeFirstF p a f = pulse p (TwoWays.gainFirst a (f p remote)) := by
  funext x y
  by_cases ep : x = p
  · subst x
    by_cases eq : y = remote
    · subst y
      simp [madeFirstF,pulse]
    · cases a <;> simp [madeFirstF,pulse,h y eq,eq,zeroJ,TwoWays.gainFirst]
  · simp [madeFirstF,pulse,ep]

theorem startField (m : Memory) : (cut true m).1.2 = seed := by
  rw [First224.direct,Split146.product]
  funext p q
  by_cases hp : p = site <;> by_cases hq : q = remote <;>
    simp [seed,pulse,j,TwoWaysGrid.pairF,Split146.leftPacket,Split146.rightPacket,
      TwoWays.pairOf,TwoWays.cmul,hp,hq,zeroJ]

theorem fromSeed : six seed bend remote = j 0 32 32 0 := by decide +kernel

theorem again : six (input false) bend remote = j 0 32 32 0 := by decide +kernel

theorem returnValue : common site remote = j (-32) 0 0 (-32) := by decide +kernel

theorem reload (f : JField) (which : f = seed ∨ f = input false) :
    (∀ q, q ≠ remote → ∀ p, six f p q = zeroJ) ∧ six f bend remote = j 0 32 32 0 := by
  rcases which with rfl | rfl
  · exact ⟨sixColumn (column _ _),fromSeed⟩
  · exact ⟨sixColumn (column _ _),again⟩

theorem bendFocus (f : JField) (which : f = seed ∨ f = input false) :
    madeFirstF bend true (six f) = out := by
  rw [focus _ _ _ (reload f which).1,(reload f which).2]
  rfl

theorem homeFocus (a : Bool) : madeFirstF site a common = input a := by
  have one : ∀ q, q ≠ remote → ∀ p, common p q = zeroJ := sixColumn (column _ _)
  rw [focus common site a one,returnValue]
  cases a <;> rfl

end Seeker.Relative225
