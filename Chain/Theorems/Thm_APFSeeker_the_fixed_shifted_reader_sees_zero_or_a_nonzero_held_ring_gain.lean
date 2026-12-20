/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_fixed_shifted_reader_sees_zero_or_a_nonzero_held_ring_gain
title: The shifted fixed assay has one exact gain for every held pair at either timing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The shifted fixed assay has one exact gain for every held pair at either timing. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_only_the_earlier_arrival_has_opposite_entries_at_the_pair_reader
import Definitions.Def_APFSeeker_TheHomeColumnsAndTheFourDestinationReadings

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

open Seeker.RingTest (D)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (pos mix)
open APFOne.CornerScalar (num joint)

theorem hitIff (m : Memory) (i : Bool) (s : St Fork240.both)
    (f : s.1.2 = mix (outputField (home m i))) :
    runs Fork240.hit s ↔ i = false := by
  let j := home m i
  rw [Fork240.pairGate s (4*j.1.z) (-4*j.1.y) (4*j.2.x) (-4*j.2.r) f]
  have p : (4*j.2.x = -(4*j.1.z) ∧ -4*j.2.r = -(-4*j.1.y)) ↔ Source241.opposed j := by
    unfold Source241.opposed
    omega
  rw [p,(entries m i).2]
  cases i <;> decide

theorem shifted (d e : D) (i : Bool) :
    let z := Contact249.output d
    let F := mix (outputField (home (canonical97 d e) i))
    F (pos true) (pos true) =
      if i then zeroJ else (⟨128*(z.1+z.2),128*(z.2-z.1),0,0⟩,zeroJ.2) := by
  intro z F
  have h : heading (canonical97 d e) = Contact249.output (Seeker.RingTest.J d) :=
    congrArg Contact249.output (Contact249.shown (Fork240.factors true true) d e)
  dsimp only [F,outputField]
  rw [(Fork240.mixedLaw _ _ _ _).1]
  have p := Arrival255.coefficients (canonical97 d e)
  unfold heading at h
  cases i
  · unfold home target
    rw [p.2,h]
    rcases d with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  · unfold home target
    rw [p.1,h]
    rcases d with ⟨a,b⟩
    cases a <;> cases b <;> rfl

end Seeker.Home263
