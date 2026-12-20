/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_four_actual_destinations_reassemble_Sibs_corner_without_a_uniform_field
title: The four actual destinations read the common corner of a localized pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The four actual destinations read the common corner of a localized pair. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheHomeColumnsAndTheFourDestinationReadings
import Definitions.Def_APFSib_TheJointLaidAlongTheNextAxisBothWaysRelayedTheCommonCorner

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

open Seeker.Fork240 (pos mix mixedLaw raw)
open APFSib.TheTieAlongTheAxes (nextJ)

theorem destinations (a b c d : ℤ) :
    collect (mix (seed a b c d)) = nextJ (raw a b c d) := by
  obtain ⟨pp,pn,np,nn⟩ := mixedLaw a b c d
  simp only [collect,pp,pn,np,nn]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [nextJ,raw,MarkWorld.relay]

theorem localMode (a b c d : ℤ) :
    (∃ u v, nextJ (raw a b c d) = TwoWays.jcmul u v (raw a b c d)) ↔
    c = -a ∧ d = -b := by
  constructor
  · rintro ⟨u,v,h⟩
    have x := congrArg (fun j : Joint2 => j.1.r) h
    have y := congrArg (fun j : Joint2 => j.1.x) h
    simp [nextJ,raw,MarkWorld.relay,TwoWays.jcmul,TwoWays.cmul] at x y
    omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨0,-2,?_⟩
    apply Prod.ext <;> apply Num4.ext <;>
      simp [nextJ,raw,MarkWorld.relay,TwoWays.jcmul,TwoWays.cmul] <;> ring

theorem moves (a b c d : ℤ) (live : (a,b) ≠ ((0,0) : ℤ × ℤ)) (u v : ℤ) :
    mix (seed a b c d) ≠ CornerScalar.field (u,v) (seed a b c d) := by
  intro h
  obtain ⟨pp,pn,_,_⟩ := mixedLaw a b c d
  rw [h] at pp pn
  simp [CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,
    seed,onlyAtJ,site,pos,zeroJ,V3.mk.injEq] at pp pn
  exact live (Prod.ext (by omega) (by omega))

end Seeker.Home263
