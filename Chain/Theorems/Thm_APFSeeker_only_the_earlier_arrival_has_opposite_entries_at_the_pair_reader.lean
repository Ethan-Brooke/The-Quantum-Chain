/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_only_the_earlier_arrival_has_opposite_entries_at_the_pair_reader
title: Both full fields can open the home maker but opposition holds only for immediate arrival
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Both full fields can open the home maker but opposition holds only for immediate arrival. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoMoreFirstWayLapsAtTheOriginalHome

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

open Seeker.Source241 (opposed alive)
open APFOne.CornerScalar (num joint)

theorem entries (m : Memory) (i : Bool) :
    alive (home m i) ∧ (opposed (home m i) ↔ i = true) := by
  let d := Seeker.Contact249.headRead (Origin248.entrance m true)
  have h (x : Seeker.RingTest.D) (b : Bool) :
      let v := Seeker.Contact249.output x
      let u : Num4 := ⟨v.1,v.2,-v.1,-v.2⟩
      let t : Num4 := ⟨v.1,v.2,v.1,v.2⟩
      let j := joint (8,0) (returnRows b (if b then (u,u) else (t,⟨-v.1,-v.2,-v.1,-v.2⟩)))
      alive j ∧ (opposed j ↔ b = true) := by
    rcases x with ⟨a,c⟩
    cases b <;> cases a <;> cases c <;> simp [alive,opposed,returnRows,joint,num,
      TwoWays.cmul,Seeker.Contact249.output,APFMark.Inside.signZ]
  cases i
  · unfold home target
    rw [(Arrival255.coefficients m).2]
    exact h d false
  · unfold home target
    rw [(Arrival255.coefficients m).1]
    exact h d true

end Seeker.Home263
