/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_both_arrivals_can_make_early_at_the_home_pair_key_and_both_can_skip_it
title: The optional early make has an actual positive guard at both timings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The optional early make has an actual positive guard at both timings. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_whole_home_slice_is_determined_at_both_arrivals_after_two_more_laps
import Theorems.Thm_APFSeeker_only_the_earlier_arrival_has_opposite_entries_at_the_pair_reader
import Theorems.Thm_APFSeeker_the_common_extra_laps_and_optional_home_make_never_add_a_fourth_address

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

open Seeker.Write259 (key)
open APFPaper6.TwoWaysGrid (pairOpen gainPair)

theorem center (m : Memory) (i : Bool) :
    (aim m i).1.2 site site = home m i := by
  rw [focused,onlyAtJ,if_pos ⟨rfl,rfl⟩]

theorem earlyOpen (m : Memory) (i : Bool) :
    runs (TurnWriter.writer site) (aim m i) := by
  change pairOpen false ((aim m i).1.2 site site)
  rw [center]
  have nz := (entries m i).1
  intro h
  exact nz (congrArg (fun j : Joint2 => (j.1.y,j.1.z)) h)

theorem toLaunch (m : Memory) (i use : Bool) :
    Executes step (toStart m i use) (src m) (start m i use) := by
  rw [form,executes_append]
  refine ⟨aim m i,?_,?_⟩
  · exact (executes_append step _ _ _ _).mpr
      ⟨_,Write259.resetReached m i,(loopRun m i).1⟩
  · cases use
    · rfl
    · exact ⟨_,⟨earlyOpen m i,rfl⟩,rfl⟩

theorem initialBit (m : Memory) (i use : Bool) :
    (six (start m i use)).1.1 key = use ∧ (written (start m i use)).1.1 key = true := by
  constructor
  · cases use
    · cases i <;> rfl
    · change Function.update (aim m i).1.1 key true key = true
      exact Function.update_self ..
  · change Function.update (six (start m i use)).1.1 key true key = true
    exact Function.update_self ..

end Seeker.Home263
