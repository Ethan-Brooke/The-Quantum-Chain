/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_two_source_columns_superpose_under_each_typed_first_way_lap
title: The column superposition commutes with every tick used in the two returns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The column superposition commutes with every tick used in the two returns. Supplied original world and source. Both schedules use the original pair address.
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
open APFOne.CornerScalar (num)

theorem superpose (a b c d : ℤ) :
    lane a b c d = fun p => combine a b c d (lane 1 0 0 0 p) (lane 0 0 1 0 p) := by
  funext p
  simp only [lane]
  split_ifs <;> simp [combine,num,TwoWays.cmul]

theorem addTick (a b c d : ℤ) (k : Fin 3) (f g : V3 → Num4) :
    MarkGrid.tickField k (fun p => combine a b c d (f p) (g p)) =
    fun p => combine a b c d (MarkGrid.tickField k f p) (MarkGrid.tickField k g p) := by
  funext p
  apply Num4.ext <;> simp [combine,num,TwoWays.cmul,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem linear (a b c d : ℤ) (i : Bool) :
    runLane i (lane a b c d) =
    combine a b c d (runLane i (lane 1 0 0 0)) (runLane i (lane 0 0 1 0)) := by
  rw [superpose a b c d]
  cases i <;> simp only [runLane,singleLap,addTick,if_true,Bool.false_eq_true,if_false]

end Seeker.Home263
