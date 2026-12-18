/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_two_measured_arrivals_write_distinct_gains_on_every_held_pair
title: The two measured timings write distinct gains at the actual pair writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The two measured timings write distinct gains at the actual pair writer. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_six_ticks_and_writer_preserve_the_full_held_task_after_the_probe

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

open Seeker.RingTest (D J)
open Seeker.Five097 (canonical97)
open Seeker.Contact249 (output)

theorem canonical (d e : D) (i : Bool) :
    let z := output d
    let p := if i then z else (z.1-z.2,z.2+z.1)
    (written (start (canonical97 d e) i)).1.2 = seed (32*p.1) (32*p.2) 0 0 := by
  intro z p
  have hh : heading (canonical97 d e) = output (J d) :=
    congrArg output (Contact249.shown (Fork240.factors true true) d e)
  rw [result,hh]
  rcases d with ⟨a,b⟩
  cases i <;> cases a <;> cases b <;> rfl

theorem power (d e : D) (i : Bool) :
    let u := ((written (start (canonical97 d e) i)).1.2 site site).1
    u.y*u.y + u.z*u.z = if i then 2048 else 4096 := by
  rw [canonical]
  rcases d with ⟨a,b⟩
  cases i <;> cases a <;> cases b <;> rfl

end Seeker.Probe262
