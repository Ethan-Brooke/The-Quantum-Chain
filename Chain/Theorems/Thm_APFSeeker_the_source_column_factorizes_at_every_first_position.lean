/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_source_column_factorizes_at_every_first_position
title: The placed field at every first position follows the actual source column
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The placed field at every first position follows the actual source column. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheExtremalPairAndTheFiveWorldTurns

set_option autoImplicit false

namespace Seeker.Persistence270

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

open Seeker.Home263 (view column lapOne extend onTick)
open Seeker.FieldLap130 (singleLap)
open Seeker.Write259 (cleared)

theorem firstPart (s i : Bool) (m : Memory) (q p : V3) :
    view s ((extend (cleared m i)).1.2 p q) = lanes i (column s q (src m).1.2) p := by
  have lapEq (x : Room) : (afterLap true x).1.2 = lapOne x.1.2 := rfl
  have e (x : Room) : (extend x).1.2 = lapOne (lapOne x.1.2) := by
    rw [extend,lapEq,lapEq]
  have v (F : JField) : view s (F p q) = column s q F p := rfl
  rw [e,v]
  have h : (cleared m i).1.2 = if i then (src m).1.2 else lapOne (src m).1.2 := by
    cases i
    · exact lapEq (src m)
    · rfl
  rw [h]
  cases i <;> simp only [lanes,singleLap,lapOne,onTick,if_true,Bool.false_eq_true,if_false]

end Seeker.Persistence270
