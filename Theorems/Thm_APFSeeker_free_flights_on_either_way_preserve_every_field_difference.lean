/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_free_flights_on_either_way_preserve_every_field_difference
title: No finite sequence of free field ticks on either way can remove a nonzero field or merge different fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: No finite sequence of free field ticks on either way can remove a nonzero field or merge different fields. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_free_ticks_transport_the_sum_of_the_two_parts

set_option autoImplicit false

namespace Seeker.Remainder269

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

open Seeker.Source242 (transpose transposeTwice faithful)

theorem firstFaithful (k : Fin 3) {F G : JField} (eq : tickFirst k F = tickFirst k G) :
    F = G := by
  have flip (X : JField) : transpose (tickFirst k X) = tickSecond k (transpose X) := rfl
  have same := congrArg transpose eq
  rw [flip,flip] at same
  have out := congrArg transpose (faithful k same)
  rw [transposeTwice,transposeTwice] at out
  exact out

theorem faithfulFlight (l : List (Bool × Fin 3)) (F G : JField) :
    let advance := fun (X : JField) (s : Bool × Fin 3) =>
      if s.1 then tickFirst s.2 X else tickSecond s.2 X
    l.foldl advance F = l.foldl advance G ↔ F = G := by
  induction l generalizing F G with
  | nil => exact Iff.rfl
  | cons s l ih =>
    intro advance
    rw [List.foldl_cons,List.foldl_cons]
    refine (ih _ _).trans ⟨?_,by rintro rfl; rfl⟩
    intro h
    cases s with
    | mk b k =>
      cases b
      · exact faithful k h
      · exact firstFaithful k h

theorem zeroFlight (l : List (Bool × Fin 3)) (F : JField) :
    let advance := fun (X : JField) (s : Bool × Fin 3) =>
      if s.1 then tickFirst s.2 X else tickSecond s.2 X
    l.foldl advance F = (fun _ _ => zeroJ) ↔ F = (fun _ _ => zeroJ) := by
  intro advance
  let z : JField := fun _ _ => zeroJ
  have stable : l.foldl advance z = z := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have h : advance z s = z := by
        cases s with
        | mk b k => cases b <;> rfl
      rw [List.foldl_cons,h,ih]
  have h : l.foldl advance F = l.foldl advance z ↔ F = z := faithfulFlight l F z
  rw [stable] at h
  exact h

end Seeker.Remainder269
