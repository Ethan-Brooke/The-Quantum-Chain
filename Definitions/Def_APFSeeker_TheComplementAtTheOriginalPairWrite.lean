/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_TheComplementAtTheOriginalPairWrite
title: The retained projection and mathematical remainder at the original pair writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: The retained projection and mathematical remainder at the original pair writer. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_old_address_can_screen_the_wait_but_is_not_required_to_do_so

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

def kept (F : JField) := TwoWaysGrid.madePairF site false F

def rest (F : JField) : JField := fun p q =>
  if p = site ∧ q = site then gainPair true (F p q) else F p q

def square (z : Num4) := z.r*z.r + z.x*z.x + z.y*z.y + z.z*z.z

def squared (j : Joint2) := square j.1 + square j.2

def joinBack (w : Room) (R : JField) (old : Bool) : Room :=
  ((Function.update w.1.1 Write259.key old, addField w.1.2 R), w.2)

def late (F : JField) := fly (fly (Home263.lapOne F))

def test : Word Fr gTwo gTwo :=
  (lap true).append (TurnWriter.writeServe site)

noncomputable def offered (m : Memory) (e : Bool) : Word Fr gTwo gTwo :=
  (Home263.toStart m true e).append (Coupling.motion.append test)

end Seeker.Remainder269
