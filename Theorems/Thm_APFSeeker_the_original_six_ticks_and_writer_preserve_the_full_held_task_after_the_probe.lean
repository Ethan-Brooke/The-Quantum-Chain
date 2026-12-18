/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_original_six_ticks_and_writer_preserve_the_full_held_task_after_the_probe
title: The original six ticks and writer preserve the full carried task after the probe
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The original six ticks and writer preserve the full carried task after the probe. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_timing_is_exactly_the_side_that_the_earlier_make_accepts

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

theorem homeWrite (x : Room) (j : Joint2) (loc : x.1.2 site = onlyAtJ site site j site)
    (a : Source241.alive j) :
    runs (TurnWriter.writer site) (six x) ∧
    (written x).1.2 = seed (4*j.1.z) (-4*j.1.y) (4*j.2.x) (-4*j.2.r) := by
  let t : Room := ((x.1.1,onlyAtJ site site j),x.2)
  have eq := (Arrival255.onSix (s := x) (t := t) ⟨rfl,loc,rfl⟩).2.1
  have w := (Source241.opens t j rfl).mpr
    (fun h => a (Prod.ext h.1 h.2.1))
  constructor
  · change TwoWaysGrid.pairOpen false ((six x).1.2 site site)
    rw [eq]
    exact w
  · have e : written x = written t := by
      have q := Arrival255.writeHere (Arrival255.onSix (s := x) (t := t) ⟨rfl,loc,rfl⟩)
        (z := written t) ⟨w,rfl⟩
      exact q.2.symm
    rw [e]
    exact Source241.fieldAtWrite t j rfl

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let x := start m i
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) :=
  Source241.fullRun C hc hr _ (homeWrite _ _ (focused m i) (alive m i)).1

theorem result (m : Memory) (i : Bool) :
    let h := heading m
    let v := if i then h else (h.1-h.2,h.2+h.1)
    (written (start m i)).1.2 = seed (32*v.2) (-32*v.1) 0 0 := by
  intro h v
  rw [(homeWrite _ _ (focused m i) (alive m i)).2]
  cases i
  · rw [(amplitudes m).2]
    simp [v,h,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ]
    ring_nf
  · rw [(amplitudes m).1]
    simp [v,h,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ]
    ring_nf

end Seeker.Probe262
