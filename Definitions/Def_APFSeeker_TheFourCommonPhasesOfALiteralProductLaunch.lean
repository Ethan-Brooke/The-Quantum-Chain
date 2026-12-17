/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_TheFourCommonPhasesOfALiteralProductLaunch
title: The orbit of a supplied one-cell product under a common quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The orbit of a supplied one-cell product under a common quarter turn. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTestFromTheWriterCutAndTheLocalizedOriginalStart

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

def unitPhase (a b : ℤ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1)

def orbit (i j : Bool) (F : JField) : Prop :=
  ∃ a b : ℤ, unitPhase a b ∧ F = CornerScalar.field (a,b) (cross i j).1.2

end Seeker.Source241
