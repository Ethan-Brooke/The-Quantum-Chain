/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_the_two_exact_signed_rows_recover_the_source_and_sort_its_next_forward_heading
title: Opposite mixing phases on a single input recover both components and sort the next relay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: Opposite mixing phases on a single input recover both components and sort the next relay. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_counted_eighth_turns_are_the_exact_native_outputs_for_every_joint_at_one_site

set_option autoImplicit false

namespace Seeker.Join219
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

theorem recovery (v : Num4) :
    add4 (stream v plus) (stream v minus) = mult 2 v ∧
    mix (-1) (stream v plus) = mult 2 v ∧
    mix 1 (stream v minus) = mult 2 v := by
  rw [byRows plus 1 leftPlus rightPlus,byRows minus (-1) leftMinus rightMinus]
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp only [add4,mix,mult] <;> ring

theorem sorting (v : Num4) :
    MarkWorld.relay (stream v plus) = ⟨-2*v.z,2*v.y,2*v.r,2*v.x⟩ ∧
    MarkWorld.relay (stream v minus) = ⟨2*v.r,2*v.x,2*v.z,-2*v.y⟩ := by
  rw [byRows plus 1 leftPlus rightPlus,byRows minus (-1) leftMinus rightMinus]
  constructor <;> ext <;> simp only [mix,MarkWorld.relay] <;> ring

theorem energy (v : Num4) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let q := mix s v
    q.r^2 + q.x^2 + q.y^2 + q.z^2 = 2*(v.r^2+v.x^2+v.y^2+v.z^2) := by
  rcases hs with rfl | rfl <;> simp only [mix] <;> ring

theorem complexReading (v : Num4) (s : ℤ) :
    let w := mix s v
    let a : ℂ := v.r + v.x * Complex.I
    let b : ℂ := v.y + v.z * Complex.I
    (w.r : ℂ) + w.x * Complex.I = a + s * Complex.I * b ∧
    (w.y : ℂ) + w.z * Complex.I = b + s * Complex.I * a := by
  dsimp only [mix]
  push_cast
  constructor
  · linear_combination - (s : ℂ) * v.z * Complex.I_sq
  · linear_combination - (s : ℂ) * v.x * Complex.I_sq

end

end Seeker.Join219
