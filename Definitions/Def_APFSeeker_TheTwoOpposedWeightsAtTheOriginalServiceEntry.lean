/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_TheTwoOpposedWeightsAtTheOriginalServiceEntry
title: The weights of the opposed entries and the two possible times to begin the original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The weights of the opposed entries and the two possible times to begin the original service. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoExchangeSignsBeforeTheOriginalWrite

set_option autoImplicit false

namespace Seeker.Balance268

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

def weight (a b : ℤ) := a*a + b*b

def up (j : Joint2) := weight j.1.y j.1.z
def down (j : Joint2) := weight j.2.r j.2.x
def balanced (j : Joint2) := up j = down j

def rowBalance (j : Joint2) :=
  weight j.1.r j.1.x + up j = down j + weight j.2.y j.2.z

def columnBalance (j : Joint2) :=
  weight j.1.r j.1.x + down j = up j + weight j.2.y j.2.z

def waitFor : Bool → Word Fr gTwo gTwo
  | true => .nil _
  | false => lap true

noncomputable def through (m : Memory) (i t : Bool) : Word Fr gTwo gTwo :=
  ((toCorner m i true).append (waitFor t)).append Coupling.trial

end Seeker.Balance268
