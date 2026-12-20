/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_filter_return_reconstructs_the_whole_receiving_slice_for_the_serving_word
title: The filter and return reconstruct the full slice used by the original writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The filter and return reconstruct the full slice used by the original writer. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_earlier_and_later_fields_put_opposite_rows_at_the_lower_corner
import Theorems.Thm_APFSeeker_the_first_way_lap_returns_the_selected_row_at_a_known_phase
import Theorems.Thm_APFSeeker_the_returned_row_map_commutes_with_every_step_of_inlet_reconstruction

set_option autoImplicit false

namespace Seeker.Probe262

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4)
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

theorem wholeSlice (m : Memory) (i : Bool) :
    (backHome m i).1.2 site = inlet (input m i) site := by
  funext q
  rw [input,packetMap]
  let j := inlet (prepared m (!i)) site q
  change lapOne (madeFirstF bottom i (cleared m i).1.2) site q = returned i j
  have a := atLow m i q
  cases i
  · exact pull (lowRow j) false (cleared m false).1.2 q a
  · exact pull j.1 true (cleared m true).1.2 q a

theorem focused (m : Memory) (i : Bool) :
    (start m i).1.2 site = onlyAtJ site site (CornerScalar.joint (8,0) (input m i)) site := by
  let t := Past245.source named83 (input m i)
  have h : (backHome m i).1.2 site = t.1.2 site := wholeSlice m i
  have e := Arrival255.onSecond 0 (Arrival255.onSecond 2 (Arrival255.onSecond 1 h))
  exact e.trans (congrFun (Loader244.lapHere (input m i) t rfl) site)

end Seeker.Probe262
