/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_early_home_make_and_its_omission_leave_the_identical_original_write_and_finish
title: The optional earlier projection is invisible in the entire written and finished rooms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The optional earlier projection is invisible in the entire written and finished rooms. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_writer_overwrites_its_own_key_and_projects_the_same_entries_from_either_start
import Theorems.Thm_APFSeeker_both_arrivals_can_make_early_at_the_home_pair_key_and_both_can_skip_it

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
open Seeker.Source241 (initial)

theorem projected (m : Memory) (i use : Bool) :
    (start m i use).1.2 site = onlyAtJ site site (sectionAt (home m i) use) site := by
  cases use
  · exact focused m i
  · change onlyAtJ site site (TwoWaysGrid.gainPair false ((aim m i).1.2 site site)) site = _
    rw [center]
    rfl

theorem clean (m : Memory) (i use : Bool) :
    ∀ r, r ≠ key → (start m i use).1.1 r = false := by
  intro r h
  cases use
  · cases i <;> rfl
  · change Function.update (aim m i).1.1 key true r = false
    rw [Function.update_of_ne h]
    cases i <;> rfl

theorem stamp (m : Memory) (i use : Bool) :
    runs (TurnWriter.writer site) (six (start m i use)) ∧
    written (start m i use) = written (initial (home m i)) := by
  apply sameRoom _ _ use (projected m i use) (clean m i use) _ (entries m i).1
  cases use <;> rfl

theorem omission (m : Memory) (i : Bool) :
    written (start m i true) = written (start m i false) ∧
    ready (start m i true) = ready (start m i false) := by
  have eq := (stamp m i true).2.trans (stamp m i false).2.symm
  exact ⟨eq,congrArg ServingMotion.finish eq⟩

end Seeker.Home263
