/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_TheIntegerAndRootThreePartsOfAReadingAtOneMomentum
title: The two coefficient classes and the literal observation at every typed cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The two coefficient classes and the literal observation at every typed cut. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_native_output_has_even_the_two_lower_entries_required_by_the_second_Dirac_reading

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

def integral (z : ℂ) : Prop := ∃ a b : ℤ, z = (a:ℂ)+(b:ℂ)*I

def sameParts (c z : ℂ) : Prop := gap (z + conj (c*z)) ∧ integral (z - conj (c*z))

def sampleRow {g : Ctx} (x : St g) : Packet :=
  fun q => toC (x.1.2 site q).1

def test (F G : Packet) (g : ℂ) : Prop :=
  fits F G id id g (Real.pi/4) 1 (0,0,theta)

def nativeGain : ℂ := (2 * Real.sqrt 2 : ℝ)
end

end Seeker.Return215
