/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_physical_quarter_turn_passes_through_the_entire_incoming_packet
title: The field turn commutes with the backward encoding and has period four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The field turn commutes with the backward encoding and has period four. The original world is supplied. Field assignments are distinguished from native steps.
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

theorem backTurn (a : Fin 3) (F : JField) :
    turnField (backRow a F) = backRow a (turnField F) := by
  funext p q
  simp [turnField,backRow,turnJ,back,turnInPlace,uTurn,qmul,Num4.ext_iff]
  ring_nf
  simp

theorem atTurn (u : Joint2) : turnField (inlet u) = inlet (turnJ u) := by
  unfold inlet packet
  rw [backTurn,backTurn,backTurn]
  have e : turnField (onlyAtJ site site u) = onlyAtJ site site (turnJ u) := by
    funext p q
    by_cases h : p = site ∧ q = site
    · simp [onlyAtJ,turnField,h]
    · simp [onlyAtJ,turnField,h,turnJ,zeroJ,turnInPlace,uTurn,qmul]
  rw [e]

theorem fieldCycle (F : JField) : turnField (turnField (turnField (turnField F))) = F := by
  funext p q
  simp [turnField,turnJ,turnInPlace,uTurn,qmul]

theorem spinCycle (x : View) : spin (spin (spin (spin x))) = x := by
  simp [spin,J,fieldCycle]

theorem slideCycle (x : View) : slide (slide (slide (slide x))) = x := by
  simp [slide,J]

end Seeker.Past245
