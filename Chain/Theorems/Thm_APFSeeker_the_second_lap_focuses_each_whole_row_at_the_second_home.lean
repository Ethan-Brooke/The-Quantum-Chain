/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_second_lap_focuses_each_whole_row_at_the_second_home
title: The same native second flight brings each extremal row to its calculated home value
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The same native second flight brings each extremal row to its calculated home value. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_source_column_factorizes_at_every_first_position
import Theorems.Thm_APFSeeker_the_extremal_first_position_is_live_and_its_five_images_are_empty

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

open Seeker.Home263 (lane view onTick extend sourceColumn both)
open Seeker.Write259 (cleared)
open Seeker.Loader244 (inlet)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)

theorem rowAt (m : Memory) (i : Bool) (p : V3) (h : p ∈ corner i :: images i) (q : V3) :
    (extend (cleared m i)).1.2 p q =
      outside (decide (p = corner i)) (inlet (packetAt (gainFor m false) false) site q) := by
  apply both
  intro s
  rw [firstPart,sourceColumn,cornerLane _ _ _ _ i p h]
  by_cases hit : p = corner i <;> cases s <;>
    simp [shape,outside,hit,view,swapJ,num,zeroJ,cmul]

theorem rowTick (k : Fin 3) (b : Bool) (p : V3) (F G : JField)
    (h : ∀ q, F p q = outside b (G site q)) :
    ∀ q, tickSecond k F p q = outside b (tickSecond k G site q) := by
  intro q
  cases b <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [tickSecond,h,outside,zeroJ,num,cmul,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem rowFly (b : Bool) (p : V3) (F G : JField)
    (h : ∀ q, F p q = outside b (G site q)) :
    ∀ q, fly F p q = outside b (fly G site q) :=
  rowTick 0 b p _ _ (rowTick 2 b p _ _ (rowTick 1 b p _ _ h))

theorem firstFocus (m : Memory) (i : Bool) (p : V3) (h : p ∈ corner i :: images i) (q : V3) :
    (start m i false).1.2 p q = outside (decide (p = corner i))
      (onlyAtJ site site (joint (8,0) (packetAt (gainFor m false) false)) site q) := by
  let j := packetAt (gainFor m false) false
  have delivered : fly (inlet j) = onlyAtJ site site (joint (8,0) j) :=
    Loader244.lapHere j (((src m).1.1,inlet j),m) rfl
  have eq := rowFly (decide (p = corner i)) p (extend (cleared m i)).1.2
    (inlet j) (rowAt m i p h) q
  rw [delivered] at eq
  exact eq

end Seeker.Persistence270
