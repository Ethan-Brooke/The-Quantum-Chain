/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_same_shifted_reader_after_service_opens_on_delay_and_on_delay_alone
title: A fixed positive assay after both services opens exactly on the delayed path
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: A fixed positive assay after both services opens exactly on the delayed path. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_early_home_make_and_its_omission_leave_the_identical_original_write_and_finish
import Theorems.Thm_APFSeeker_the_fixed_shifted_reader_sees_zero_or_a_nonzero_held_ring_gain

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

open Seeker.Fork240 (joined hit mix)
open Seeker.Write259 (key)
open Seeker.Source241 (initial)

theorem wholeField (m : Memory) (i use : Bool) :
    (ready (start m i use)).1.2 = outputField (home m i) := by
  change (written (start m i use)).1.2 = _
  rw [(stamp m i use).2]
  exact Source241.fieldAtWrite _ (home m i) rfl

theorem assay (m : Memory) (i use : Bool) :
    runs hit (joined (ready (start m i use))) ↔ i = false :=
  hitIff m i _ (congrArg mix (wholeField m i use))

theorem signal (d e : Seeker.RingTest.D) (i use : Bool) :
    let z := Contact249.output d
    let s := joined (ready (start (Seeker.Five097.canonical97 d e) i use))
    let p := Fork240.pos true
    s.1.2 p p =
      if i then zeroJ else (⟨128*(z.1+z.2),128*(z.2-z.1),0,0⟩,zeroJ.2) := by
  intro z s p
  have k : s.1.2 = mix (outputField (home (Seeker.Five097.canonical97 d e) i)) :=
    congrArg mix (wholeField _ i use)
  rw [k]
  exact shifted d e i

theorem onlyPair (m : Memory) (i use : Bool) :
    ∀ k, (ready (start m i use)).1.1 k = true ↔ k = key := by
  intro k
  change Function.update (start m i use).1.1 key true k = true ↔ _
  by_cases e : k = key
  · rw [e,Function.update_self]
    simp
  · rw [Function.update_of_ne e,clean m i use k e]
    simp [e]

end Seeker.Home263
