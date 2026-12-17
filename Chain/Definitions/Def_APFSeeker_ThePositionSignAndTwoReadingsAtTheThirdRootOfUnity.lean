/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_ThePositionSignAndTwoReadingsAtTheThirdRootOfUnity
title: The conjugation law of a native joint and its two Fourier readings at a fixed third momentum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The conjugation law of a native joint and its two Fourier readings at a fixed third momentum. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_with_the_full_original_task_and_bill_each_pair_of_native_flights_misses_at_least_one_moving_reading

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def unitFour (c : ℂ) : Prop := c = 1 ∨ c = -1 ∨ c = I ∨ c = -I

def tag (p : V3) := ph (shifted 0) p

def rowLaw (c : ℂ) (x : Num4) : Prop :=
  conj (toC x).1 = c * (toC x).1 ∧ conj (toC x).2 = -c * (toC x).2

def jointLaw (c : ℂ) (x : Joint2) : Prop := rowLaw c x.1 ∧ rowLaw (-c) x.2

def fieldLaw (c : ℂ) (F : JField) : Prop :=
  ∀ p q, jointLaw (c * tag p * tag q) (F p q)

def finiteBox (F : JField) : Prop :=
  ∃ S : Finset V3, ∀ p q, (p ∉ S ∨ q ∉ S) → F p q = zeroJ

def native (F : JField) : Prop := finiteBox F ∧ ∃ c, unitFour c ∧ fieldLaw c F

def theta : ℝ := 2*Real.pi/3
def mode : Momentum := (0,0,(theta:ℂ))
def gap (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = (Real.sqrt 3 : ℂ) * ((a:ℂ) + (b:ℂ)*I)
end

end Seeker.Return215
