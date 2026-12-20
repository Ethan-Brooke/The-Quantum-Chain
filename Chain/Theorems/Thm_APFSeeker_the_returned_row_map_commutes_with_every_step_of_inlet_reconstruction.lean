/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_returned_row_map_commutes_with_every_step_of_inlet_reconstruction
title: The returned row map commutes with each inverse step of the second way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The returned row map commutes with each inverse step of the second way. Supplied original world and source. The earlier field test keeps its own address.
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

open Seeker.Source242 (packet back backRow)

theorem backStep (i : Bool) (a : Fin 3) (F : JField) :
    backRow a (fun p q => returned i (F p q)) =
      (fun p q => returned i (backRow a F p q)) := by
  funext p q
  cases i <;> apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
    simp [backRow,back,returned,turn,lowRow,zeroJ] <;> ring

theorem packetMap (i : Bool) (j : Joint2) (p q : V3) :
    inlet (returned i j) p q = returned i (inlet j p q) := by
  have e : onlyAtJ site site (returned i j) =
      (fun x y => returned i (onlyAtJ site site j x y)) := by
    funext x y
    simp only [onlyAtJ]
    split
    · rfl
    · cases i <;> rfl
  rw [inlet,e,packet,backStep,backStep,backStep]
  rfl

end Seeker.Probe262
