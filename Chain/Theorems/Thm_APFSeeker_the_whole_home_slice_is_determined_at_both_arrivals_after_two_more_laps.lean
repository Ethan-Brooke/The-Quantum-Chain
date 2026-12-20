/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_whole_home_slice_is_determined_at_both_arrivals_after_two_more_laps
title: The native continuation delivers both complete home slices from the original field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The native continuation delivers both complete home slices from the original field. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_short_first_way_returns_on_the_two_independent_source_columns
import Theorems.Thm_APFSeeker_two_source_columns_superpose_under_each_typed_first_way_lap
import Theorems.Thm_APFSeeker_the_first_way_laps_read_both_columns_on_the_actual_two_arrival_field
import Theorems.Thm_APFSeeker_the_unequal_row_gains_pass_through_the_second_way_inlet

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

theorem fullColumn (m : Memory) (i s : Bool) (q : V3) :
    view s ((extend (cleared m i)).1.2 site q) =
      view s (returnRows i (inlet (packetAt (gainFor m i) i) site q)) := by
  rw [onFlight,sourceColumn,linear]
  cases i
  · rw [firstThree.1,firstThree.2]
    cases s <;> apply Num4.ext <;> simp [view,swapJ,returnRows,combine,CornerScalar.num,TwoWays.cmul] <;> ring
  · rw [firstTwo.1,firstTwo.2]
    cases s <;> apply Num4.ext <;> simp [view,swapJ,returnRows,combine,CornerScalar.num,TwoWays.cmul] <;> ring

theorem both {j k : Joint2} (h : ∀ s, view s j = view s k) : j = k := by
  have eq : swapJ j = swapJ k := Prod.ext (h true) (h false)
  exact congrArg swapJ eq

theorem slice (m : Memory) (i : Bool) :
    (extend (cleared m i)).1.2 site = inlet (target m i) site := by
  funext q
  rw [target,packetMap]
  exact both (fun s => fullColumn m i s q)

theorem focused (m : Memory) (i : Bool) :
    (aim m i).1.2 site = onlyAtJ site site (home m i) site := by
  let t := Past245.source named83 (target m i)
  have h : (extend (cleared m i)).1.2 site = t.1.2 site := slice m i
  have e := Arrival255.onSecond 0 (Arrival255.onSecond 2 (Arrival255.onSecond 1 h))
  exact e.trans (congrFun (Loader244.lapHere (target m i) t rfl) site)

end Seeker.Home263
