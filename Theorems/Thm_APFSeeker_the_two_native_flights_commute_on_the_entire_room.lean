/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_the_two_native_flights_commute_on_the_entire_room
title: The first and second flights commute as actions on the full original room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The first and second flights commute as actions on the full original room. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOpposedWeightsAtTheOriginalServiceEntry

set_option autoImplicit false

namespace Seeker.Balance268

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem ticks (a b : Fin 3) (F : JField) :
    tickFirst a (tickSecond b F) = tickSecond b (tickFirst a F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [tickFirst,tickSecond,swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem slide (a : Fin 3) (F : JField) :
    tickFirst a (fly F) = fly (tickFirst a F) := by
  change tickFirst a (tickSecond 0 (tickSecond 2 (tickSecond 1 F))) = _
  rw [ticks,ticks,ticks]
  rfl

theorem flights (x : Room) :
    afterLap true (afterLap false x) = afterLap false (afterLap true x) := by
  change ((x.1.1,tickFirst 0 (tickFirst 2 (tickFirst 1 (fly x.1.2)))),x.2) =
    ((x.1.1,fly (tickFirst 0 (tickFirst 2 (tickFirst 1 x.1.2)))),x.2)
  rw [slide,slide,slide]

end Seeker.Balance268
