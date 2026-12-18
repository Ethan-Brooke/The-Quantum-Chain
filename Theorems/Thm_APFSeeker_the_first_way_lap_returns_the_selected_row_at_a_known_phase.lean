/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_first_way_lap_returns_the_selected_row_at_a_known_phase
title: A first way lap returns the selected row to home with its phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: A first way lap returns the selected row to home with its phase. Supplied original world and source. The earlier field test keeps its own address.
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

theorem pull (a : Num4) (b : Bool) (F : JField) (q : V3)
    (h : F bottom q = if b then (a,zeroJ.2) else (zeroJ.1,a)) :
    lapOne (madeFirstF bottom b F) site q = (if b then a else turn a,zeroJ.2) := by
  simp only [lapOne,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay]
  simp only [madeFirstF,h]
  cases b <;>
    norm_num [turn,bottom,site,MarkGrid.ahead,MarkGrid.behind,TwoWays.gainFirst,zeroJ,V3.mk.injEq]

end Seeker.Probe262
