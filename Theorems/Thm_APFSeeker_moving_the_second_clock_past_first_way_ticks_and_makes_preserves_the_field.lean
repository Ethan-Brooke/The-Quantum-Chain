/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_moving_the_second_clock_past_first_way_ticks_and_makes_preserves_the_field
title: Moving second ticks past the first way and its filter preserves the complete returned field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Moving second ticks past the first way and its filter preserves the complete returned field. Supplied world and the original typed continuation domain.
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

open TwoWaysGrid (madeFirstF)

theorem cross (u v : Fin 3) (F : JField) :
    tickFirst u (tickSecond v F) = tickSecond v (tickFirst u F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [tickFirst,tickSecond,tickField,swapJ,MarkWorld.relay] <;> ring

theorem exchange (k : Fin 3) (F : JField) :
    madeFirstF (pos false) false (tickSecond k F) =
      tickSecond k (madeFirstF (pos false) false F) := by
  funext p q
  by_cases h : p = pos false <;>
    simp [madeFirstF,tickSecond,tickField,h,TwoWays.gainFirst,zeroJ,MarkWorld.relay]

theorem regroup (s : Room) (a : Bool) :
    (backHome (endRoom (atFirst (joined s) a))).1.2 =
      secondTail (tickSecond 1 (firstTail a (tickFirst 1 s.1.2))) := by
  let F := Fork240.mix s.1.2
  change tickSecond 0 (tickSecond 2 (tickSecond 1
    (Home263.lapOne (tickSecond 0 (tickSecond 2 (tickFirst 0 (tickFirst 2
      (atFirst (joined s) a).1.2))))))) = _
  have state : (atFirst (joined s) a).1.2 =
      if a then madeFirstF (pos false) false F else F := by cases a <;> rfl
  rw [state]
  cases a <;> simp only [F,Fork240.mix,Fork240.split,Home263.lapOne,secondTail,firstTail,
    Bool.false_eq_true,if_false,if_true,cross,exchange]

end Seeker.Choice273
