/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_original_relative_heading_requires_one_wait_modulo_four
title: Full numerical agreement determines the relative delay modulo four in a copied pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: Full numerical agreement determines the relative delay modulo four in a copied pair. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSamplesAndAChoiceMadeByTheMarks

set_option autoImplicit false

namespace Seeker.Timing247

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

theorem required : ∀ (x y : D) (i : Bool),
    (pairRead x y = CornerScalar.joint (0,2) (factors i i) ∨
     pairRead x y = CornerScalar.joint (0,-2) (factors i i)) ↔ x = aim y i := by
  decide +kernel

theorem rotation (n : ℕ) (x : D) : J^[n] x = J^[n % 4] x := by
  have c : J^[4] = id := by
    funext y
    have a : ∀ z : D, J^[4] z = z := by decide +kernel
    exact a y
  conv => lhs; rw [← Nat.mod_add_div n 4]
  rw [Function.iterate_add_apply, Function.iterate_mul, c, Function.iterate_id, id_eq]

/-- These are holding intervals in units of complete first-ring knocks. -/
theorem waitIff (n : ℕ) (x : D) (i : Bool) :
    fitsInput (pairRead (J^[n] x) x) i ↔ n % 4 = if i then 0 else 2 := by
  unfold fitsInput
  rw [required,rotation]
  have a : n % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize n % 4 = k at *
  have h : ∀ (x : D) (i : Bool) (k : Fin 4),
      J^[k.val] x = aim x i ↔ k.val = if i then 0 else 2 := by decide +kernel
  exact h x i ⟨k,a⟩

theorem timedIff : ∀ (x : D) (b i : Bool),
    (aim x b = aim x i ↔ b = i) := by decide +kernel

theorem switchRule (x : D) (b i : Bool) :
    fitsInput (pairRead (aim x b) x) i ↔ b = i :=
  (required _ _ _).trans (timedIff _ _ _)

/-- A calibration on opposite or equal headings survives a common change
of orientation. The two possible waits nevertheless both occur. -/
theorem commonTurn : ∀ (x : D) (b : Bool),
    (J (aim x b) = aim (J x) b) ∧ ((aim x b).1 == x.1) = b := by decide +kernel

end Seeker.Timing247
