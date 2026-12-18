/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_one_unpriced_first_lap_takes_the_balanced_entry_to_the_unbalanced_entry
title: Both original approaches can start at the very same focused room and differ only by one zero key first flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: Both original approaches can start at the very same focused room and differ only by one zero key first flight. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_native_flights_commute_on_the_entire_room
import Theorems.Thm_APFSeeker_the_complete_raw_reference_allows_both_projected_answers_from_one_past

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

open Seeker.Write259 (cleared)

theorem toOther (m : Memory) :
    afterLap true (start m true false) = start m false false := by
  change afterLap true (afterLap false (Home263.extend (cleared m true))) = _
  rw [flights]
  rfl

theorem oneLap (x : Room) :
    Executes step (waitFor false) x (afterLap true x) ∧
    charge (waitFor false) = ∅ ∧ (afterLap true x).1.1 = x.1.1 ∧
    (afterLap true x).2 = x.2 :=
  ⟨FieldLap130.run true x,FieldLap130.cost true,rfl,rfl⟩

theorem noLap (x : Room) :
    Executes step (waitFor true) x x ∧ charge (waitFor true) = ∅ ∧
    x.1.1 = x.1.1 ∧ x.2 = x.2 := ⟨rfl,rfl,rfl,rfl⟩

theorem waitRun (m : Memory) (t : Bool) :
    Executes step (waitFor t) (start m true false) (start m t false) ∧
    charge (waitFor t) = ∅ ∧
    (start m t false).1.1 = (start m true false).1.1 ∧
    (start m t false).2 = (start m true false).2 := by
  cases t
  · rw [← toOther]
    exact oneLap (start m true false)
  · exact noLap (start m true false)

theorem coalesce (m : Memory) (i t : Bool) :
    let w := (toCorner m i true).append (waitFor t)
    Executes step w (src m) (start m t false) ∧ charge w = charge (toCorner m i t) := by
  intro w
  obtain ⟨a,b⟩ := Order264.toBoth m i true
  obtain ⟨c,d,_⟩ := waitRun m t
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,a,c⟩,by
    unfold w
    rw [charge_append,d,Finset.union_empty,b,(Order264.toBoth m i t).2]⟩

end Seeker.Balance268
