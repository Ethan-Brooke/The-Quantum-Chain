/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_filtered_corner_returns_one_nonzero_complex_entry_at_either_timing
title: Both measured settings return a nonzero coefficient to the opposed writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Both measured settings return a nonzero coefficient to the opposed writer. Supplied original world and source. The earlier field test keeps its own address.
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

theorem amplitudes (m : Memory) :
    let h := heading m
    input m true = (⟨h.1,h.2,h.1,h.2⟩,zeroJ.2) ∧
    input m false =
      (⟨-h.1+h.2,-h.2-h.1,h.1-h.2,h.2+h.1⟩,zeroJ.2) := by
  intro h
  obtain ⟨p,q⟩ := Arrival255.coefficients m
  change prepared m true = _ at p
  change prepared m false = _ at q
  change returned true (prepared m false) = _ ∧ returned false (prepared m true) = _
  rw [p,q]
  constructor
  · rfl
  · refine Prod.ext ?_ rfl
    apply TurnRule3.Num4.ext <;> simp [returned,turn,lowRow,h,heading] <;> ring

theorem live (m : Memory) (i : Bool) :
    ((input m i).1.y,(input m i).1.z) ≠ ((0,0) : ℤ × ℤ) := by
  have k := (amplitudes m)
  cases i
  · rw [k.2]
    unfold heading
    generalize Contact249.headRead (Origin248.entrance m true) = d
    rcases d with ⟨a,b⟩
    cases a <;> cases b <;> decide
  · rw [k.1]
    exact Contact249.nonzero _

end Seeker.Probe262
