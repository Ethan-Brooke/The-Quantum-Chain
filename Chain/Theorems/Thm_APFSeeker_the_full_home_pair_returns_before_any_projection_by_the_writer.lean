/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_full_home_pair_returns_before_any_projection_by_the_writer
title: The exact field at the home pair before the make on both native histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The exact field at the home pair before the make on both native histories. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_flights_return_all_four_incoming_entries_before_the_projection
import Theorems.Thm_APFSeeker_the_actual_incoming_rows_from_the_unturned_side_and_the_number_of_laps

set_option autoImplicit false

namespace Seeker.Raw267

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

open Seeker.Home263 (sectionAt)

theorem atCut (x : Room) (j : Joint2)
    (slice : x.1.2 site = onlyAtJ site site j site) :
    here (six x) = joint (0,-4) j := by
  let y : Room := ((x.1.1,onlyAtJ site site j),x.2)
  have h := Arrival255.onSix (s := x) (t := y) ⟨rfl,slice,rfl⟩
  exact (congrFun h.2.1 site).trans (returnAll j)

theorem beforeWrite (m : Memory) (t earlier : Bool) :
    here (incoming m t earlier) = sectionAt (arrival (reference m) t) earlier := by
  unfold incoming
  rw [atCut _ _ (Home263.projected m t earlier),actualRows]
  cases earlier
  · rfl
  · exact (CornerScalar.project _ false _).symm

theorem writerAction (x : Room) :
    (written x).1.2 = onlyAtJ site site (gainPair false (here (six x))) := rfl

theorem actualWrite (m : Memory) (t earlier : Bool) :
    (written (start m t earlier)).1.2 =
      onlyAtJ site site (gainPair false (arrival (reference m) t)) := by
  rw [writerAction]
  change onlyAtJ site site (gainPair false (here (incoming m t earlier))) = _
  rw [beforeWrite]
  cases earlier <;> rfl

end Seeker.Raw267
