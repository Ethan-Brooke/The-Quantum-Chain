/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_the_same_turn_permits_both_relative_signs_but_one_identical_placement_has_equal_cross_terms
title: The common turn allows both relative signs and a repeated identical placement gives equal cross terms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The common turn allows both relative signs and a repeated identical placement gives equal cross terms. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonRawTurnAndTheEarlierFieldControl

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

theorem bothOriented (b : Bool) : oriented (spread b) := by
  rintro ⟨a,c⟩
  cases b <;> cases a <;> cases c <;> rfl

theorem signedPair (b : Bool) (x : D) :
    let n := (-2 * signZ x.1 * signZ x.2, (0 : ℤ))
    n ≠ (0,0) ∧
    pairOf (spread false x) (spread b (J x)) = CornerScalar.joint n (factors true b) := by
  obtain ⟨a,c⟩ := x
  cases b <;> cases a <;> cases c <;> exact ⟨by decide, rfl⟩

theorem realSlots (x : D) : row (J x) ≠ turn (row x) := by
  obtain ⟨a,c⟩ := x
  cases a <;> cases c <;> decide

theorem identical (f : D → Num4) (hf : oriented f) (x : D) :
    let j := pairOf (f x) (f (J x))
    j.1.y = j.2.r ∧ j.1.z = j.2.x := by
  rw [hf x]
  constructor <;> simp [turn,turnInPlace,uTurn,qmul,pairOf,TwoWays.cmul] <;> ring

theorem noOpposed (f : D → Num4) (hf : oriented f) (x : D)
    (n : ℤ × ℤ) (hn : n ≠ (0,0)) :
    pairOf (f x) (f (J x)) ≠ CornerScalar.joint n (factors true true) := by
  intro h
  have eq := identical f hf x
  dsimp only at eq
  rw [h] at eq
  simp [CornerScalar.joint,CornerScalar.num,factors,pairOf,TwoWays.cmul] at eq
  exact hn (Prod.ext (by omega) (by omega))

end Seeker.Raw243
