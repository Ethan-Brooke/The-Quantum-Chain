/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_one_continuation_distinguishes_the_two_actual_inputs_to_the_same_writer
title: A single typed test at the last incoming cut sees precisely the earlier delay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: A single typed test at the last incoming cut sees precisely the earlier delay. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheComplementAtTheOriginalPairWrite

set_option autoImplicit false

namespace Seeker.Remainder269

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem atWriter (x : Room) :
    afterLap true (six x) = six (afterLap true x) := by
  change afterLap true (afterLap false (afterLap false x)) =
    afterLap false (afterLap false (afterLap true x))
  rw [Balance268.flights,Balance268.flights]

theorem sameTest (x z : Room) :
    Executes step test (six x) z ↔ Executes step Coupling.trial (afterLap true x) z := by
  rw [test,Start256.splitAfter (FieldLap130.run true (six x)),atWriter]
  exact (Start256.splitAfter (Run128.sixRun _) (TurnWriter.writeServe site) z).symm

theorem earlyFails (m : Memory) :
    ¬ ∃ z, Executes step test (incoming m true true) z := by
  rintro ⟨z,h⟩
  have e := (sameTest (start m true true) z).mp h
  exact Balance268.blocked (start m true true)
    (gainPair false (here (start m true false))) rfl
    ⟨z,(Start256.splitAfter (FieldLap130.run true _) _ _).mpr e⟩

theorem laterSucceeds (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    Executes step test (incoming m true false) (ready (start m false false)) := by
  rw [Raw267.incoming,sameTest,Balance268.toOther]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := Balance268.trial C hc hr m true false
  exact h.1

end Seeker.Remainder269
