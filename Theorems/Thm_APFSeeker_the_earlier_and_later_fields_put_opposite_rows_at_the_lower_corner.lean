/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_earlier_and_later_fields_put_opposite_rows_at_the_lower_corner
title: Immediate and delayed arrivals put opposite rows at the lower corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Immediate and delayed arrivals put opposite rows at the lower corner. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AnEarlierWayTestAtTheLowerCorner262

set_option autoImplicit false

namespace Seeker.Probe262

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

theorem delayAt (a b : V3 → Joint2) (q : V3) :
    lapOne (loadField a b) bottom q = (zeroJ.1,lowRow (a q)) := by
  simp only [lapOne,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay]
  simp only [loadField,site,bottom,rightSource,MarkGrid.behind,MarkGrid.ahead,zeroJ,lowRow]
  norm_num [V3.mk.injEq]
  omega

theorem atLow (m : Memory) (i : Bool) (q : V3) :
    let j := inlet (prepared m (!i)) site q
    (cleared m i).1.2 bottom q = if i then (j.1,zeroJ.2) else (zeroJ.1,lowRow j) := by
  cases i
  · exact delayAt (inlet (prepared m true) site) (inlet (prepared m false) site) q
  · rfl

theorem otherClosed (m : Memory) (i : Bool) :
    ¬ runs (gate (!i)) (cleared m i) := by
  rintro ⟨q,h⟩
  change TwoWays.firstOpen (!i) ((cleared m i).1.2 bottom q) at h
  rw [atLow] at h
  cases i <;> exact h rfl

end Seeker.Probe262
