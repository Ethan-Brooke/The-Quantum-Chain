/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_TheRankOneCompletionOfTwoFreeSideEntries
title: The upper-left entry fixed by two independent Gaussian side amplitudes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The upper-left entry fixed by two independent Gaussian side amplitudes. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourIndependentIncomingAmplitudesAndTheFieldConditions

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

/-- Construct an array by specifying its second column. At squared magnitude four,
the determinant fixes the missing diagonal when the off-diagonal entries oppose. -/
def complete (b d : D) : Joint2 :=
  let x := (amp b).1
  let y := (amp b).2
  let z := (amp d).1
  let t := (amp d).2
  let sign := if x = 0 then (1 : ℤ) else -1
  (⟨sign*z,-sign*t,x,y⟩,⟨-x,-y,z,t⟩)

end Seeker.Past245
