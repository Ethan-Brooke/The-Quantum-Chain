/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_actual_incoming_rows_from_the_unturned_side_and_the_number_of_laps
title: The raw mark supplies the common heading while the length of the first flight supplies the two different matrices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The raw mark supplies the common heading while the length of the first flight supplies the two different matrices. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_full_raw_reference_and_the_actual_unturned_companion_at_the_shared_contact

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
open Seeker.Order264 (cross clear toCorner finishLaps meet)

theorem actualRows (m : Memory) (t : Bool) : home m t = rows (reference m) t := by
  have c := Arrival255.coefficients m
  unfold home Home263.target rows
  rw [heading]
  cases t
  · rw [c.2]; rfl
  · rw [c.1]; rfl

theorem beforeService (m : Memory) (t earlier : Bool) :
    here (start m t earlier) = sectionAt (rows (reference m) t) earlier := by
  unfold here
  rw [Home263.projected,onlyAtJ,if_pos ⟨rfl,rfl⟩,actualRows]

theorem fromContact (m : Memory) (i t : Bool) :
    toCorner m i t = ((cross m i).append clear).append (finishLaps t) ∧
    Executes step (clear.append (finishLaps t)) (meet m) (start m t false) := by
  have ex := (Order264.toBoth m i t).1
  rw [toCorner,Word.append_assoc,Start256.splitAfter (Order264.merge m i).1] at ex
  exact ⟨rfl,ex⟩

end Seeker.Raw267
