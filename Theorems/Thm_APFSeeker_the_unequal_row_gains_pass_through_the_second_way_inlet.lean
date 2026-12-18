/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_unequal_row_gains_pass_through_the_second_way_inlet
title: The two computed row gains act through the actual second-way inlet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The two computed row gains act through the actual second-way inlet. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoMoreFirstWayLapsAtTheOriginalHome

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

open Seeker.Source242 (packet back backRow)

theorem backStep (i : Bool) (a : Fin 3) (F : JField) :
    backRow a (fun p q => returnRows i (F p q)) =
      (fun p q => returnRows i (backRow a F p q)) := by
  funext p q
  cases i <;> apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
    simp [backRow,back,returnRows,CornerScalar.num,TwoWays.cmul] <;> ring

theorem packetMap (i : Bool) (j : Joint2) (p q : V3) :
    inlet (returnRows i j) p q = returnRows i (inlet j p q) := by
  have e : onlyAtJ site site (returnRows i j) =
      (fun x y => returnRows i (onlyAtJ site site j x y)) := by
    funext x y
    simp only [onlyAtJ]
    split
    · rfl
    · cases i <;> rfl
  rw [inlet,e,packet,backStep,backStep,backStep]
  rfl

end Seeker.Home263
