/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_FourIndependentIncomingAmplitudesAndTheFieldConditions
title: Separate phase choices on all four entries and the determinant obstruction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: Separate phase choices on all four entries and the determinant obstruction. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonSweepOfTheTwoKnockWindowsOnTheOriginalTrial

set_option autoImplicit false

namespace Seeker.Past245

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
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

/-- Both signs are free. This enumerates the four Gaussian integers of squared magnitude four. -/
def amp (x : D) : ℤ × ℤ := (signZ x.1 + signZ x.2, signZ x.1 - signZ x.2)

def plate (a b c d : D) : Joint2 :=
  (⟨(amp a).1,(amp a).2,(amp b).1,(amp b).2⟩,⟨(amp c).1,(amp c).2,(amp d).1,(amp d).2⟩)

def axial (p : Joint2) := ∃ a b c d, p = plate a b c d

/-- The determinant is evaluated on the field before service. -/
def productLaw (p : Joint2) : Prop :=
  p.1.r*p.2.y - p.1.x*p.2.z = p.1.y*p.2.r - p.1.z*p.2.x ∧
  p.1.r*p.2.z + p.1.x*p.2.y = p.1.y*p.2.x + p.1.z*p.2.r

def fits (p : Joint2) : Prop := axial p ∧ opposed p ∧ productLaw p

def axisNorm (a b : ℤ) := a*a + b*b = 4
def sized (p : Joint2) := axisNorm p.1.r p.1.x ∧ axisNorm p.1.y p.1.z ∧
  axisNorm p.2.r p.2.x ∧ axisNorm p.2.y p.2.z

def oneRow (p : Joint2) (x y : D) : Prop :=
  p = pairRead x y ∨ turnJ p = pairRead (J x) (J y) ∨
  turnJ (turnJ p) = pairRead (J (J x)) (J (J y)) ∨
  turnJ (turnJ (turnJ p)) = pairRead (J (J (J x))) (J (J (J y)))

def source (m : Memory) (p : Joint2) : Room := ((fun _ => false,inlet p),m)
noncomputable def launch (p : Joint2) := CornerScalar.state (8,0) (initial p)

end Seeker.Past245
