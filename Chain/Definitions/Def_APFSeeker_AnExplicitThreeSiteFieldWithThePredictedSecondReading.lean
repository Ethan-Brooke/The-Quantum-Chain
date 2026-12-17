/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_AnExplicitThreeSiteFieldWithThePredictedSecondReading
title: An integer field control on the original grid with two opposite sites and the home site
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: An integer field control on the original grid with two opposite sites and the home site. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_reproduces_the_first_coupled_direction_and_no_paid_pair_of_words_can_keep_it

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

def plusSite : V3 := ⟨0,0,2⟩
def minusSite : V3 := ⟨0,0,-2⟩

def display (q : V3) : Num4 :=
  if q = site then ⟨0,0,64,-32⟩
  else if q = plusSite then ⟨0,-32,0,0⟩
  else if q = minusSite then ⟨0,32,0,0⟩
  else ⟨0,0,0,0⟩

def displayField : JField := fun p q =>
  if p = site then (display q,⟨0,0,0,0⟩) else zeroJ

def control : Room := replaceGrid served displayField
end

end Seeker.Return215
