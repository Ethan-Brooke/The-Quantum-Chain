/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_first_way_laps_read_both_columns_on_the_actual_two_arrival_field
title: Both projected columns propagate from the same supplied two-arrival field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Both projected columns propagate from the same supplied two-arrival field. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheHomeColumnsAndTheFourDestinationReadings

set_option autoImplicit false

namespace Seeker.Home263

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

open Seeker.FieldLap130 (singleLap)
open Seeker.Arrival255 (later)
open Seeker.Contact249 (output)

theorem onTick (s : Bool) (k : Fin 3) (q : V3) (F : JField) :
    column s q (tickFirst k F) = MarkGrid.tickField k (column s q F) := by
  cases s <;> rfl

theorem onFlight (s : Bool) (m : Memory) (i : Bool) (q : V3) :
    view s ((extend (cleared m i)).1.2 site q) =
      runLane i (column s q (src m).1.2) := by
  have lapEq (x : Room) : (afterLap true x).1.2 = lapOne x.1.2 := rfl
  have e (x : Room) : (extend x).1.2 = lapOne (lapOne x.1.2) := by
    rw [extend,lapEq,lapEq]
  have v (F : JField) : view s (F site q) = column s q F site := rfl
  rw [e,v]
  have h : (cleared m i).1.2 = if i then (src m).1.2 else lapOne (src m).1.2 := by
    cases i
    · exact lapEq (src m)
    · rfl
  rw [h]
  cases i <;> simp only [runLane,singleLap,lapOne,onTick,if_true,Bool.false_eq_true,if_false]

theorem sourceColumn (s : Bool) (m : Memory) (q : V3) :
    let a := view s (inlet (packetAt (gainFor m true) true) site q)
    let b := view s (inlet (packetAt (gainFor m false) false) site q)
    column s q (src m).1.2 = lane a.r a.x b.r b.x := by
  intro a b
  let A := inlet (packetAt (gainFor m true) true) site q
  let B := inlet (packetAt (gainFor m false) false) site q
  have ha : A.2 = A.1 := (Arrival255.pattern m q).1
  have hb : B.2 = ⟨-B.1.r,-B.1.x,-B.1.y,-B.1.z⟩ := by
    have r : B.1 = CornerScalar.num (-q.x,0) A.1 := (Arrival255.pattern m q).2.1
    have t : B.2 = CornerScalar.num (q.x,0) A.1 := (Arrival255.pattern m q).2.2
    rw [r,t]
    apply Num4.ext <;> simp [CornerScalar.num,TwoWays.cmul]
  funext p
  change view s (if p = site then A else if p = bottom then (B.1,zeroJ.2)
    else if p = rightSource then (B.2,zeroJ.2) else zeroJ) = _
  change _ = lane (view s A).r (view s A).x (view s B).r (view s B).x p
  simp only [lane]
  split_ifs <;> cases s <;> simp [view,swapJ,ha,hb,zeroJ]

end Seeker.Home263
