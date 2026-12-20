/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_two_laps_recover_the_unscaled_home_values_of_each_way
title: The native six ticks on each way give exact integer home readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The native six ticks on each way give exact integer home readings. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheParallelHomeTestInPlaceOfTheSecondContact

set_option autoImplicit false

namespace Seeker.Choice273

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

open Seeker.Home263 (column)
open APFPaper6.TwoWays (Joint2)
open APFOne.AtAPlace (ticksAlone)

theorem atSite (v : Num4) : ticksAlone (MarkGrid.onlyAt site v) site = scaleHome v :=
  APFOne.AtAPlace.six_ticks_alone_act_at_the_origin_by_minus_four_i v

theorem plainHome (j : Joint2) :
    (firstTail false (tickFirst 1 (onlyAtJ site site j))) site =
      onlyAtJ site site (scaleHome j.1,scaleHome j.2) site := by
  funext q
  apply Home263.both
  intro s
  change column s q (firstTail false (tickFirst 1 (onlyAtJ site site j))) site = _
  simp only [firstTail,Bool.false_eq_true,if_false,Home263.lapOne,Home263.onTick]
  have u : column s q (onlyAtJ site site j) =
      MarkGrid.onlyAt site (if q = site then Home263.view s j else zeroJ.1) := by
    funext p
    by_cases a : p = site <;> by_cases b : q = site <;> cases s <;>
      simp [column,Home263.view,MarkGrid.onlyAt,onlyAtJ,swapJ,a,b,zeroJ]
  rw [u]
  change ticksAlone (MarkGrid.onlyAt site _) site = _
  rw [atSite]
  by_cases h : q = site <;> cases s <;>
    simp [h,onlyAtJ,Home263.view,swapJ,zeroJ,scaleHome]

theorem lastHome (F : JField) (j : Joint2)
    (loc : F site = onlyAtJ site site j site) :
    secondTail (tickSecond 1 F) site site = (scaleHome j.1,scaleHome j.2) := by
  have a : (fun q => (F site q).1) = MarkGrid.onlyAt site j.1 := by
    funext q
    rw [loc]
    by_cases h : q = site <;> simp [onlyAtJ,MarkGrid.onlyAt,h,zeroJ]
  have b : (fun q => (F site q).2) = MarkGrid.onlyAt site j.2 := by
    funext q
    rw [loc]
    by_cases h : q = site <;> simp [onlyAtJ,MarkGrid.onlyAt,h,zeroJ]
  change (ticksAlone (fun q => (F site q).1) site,
    ticksAlone (fun q => (F site q).2) site) = _
  rw [a,b,atSite,atSite]

end Seeker.Choice273
