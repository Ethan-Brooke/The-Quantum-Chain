/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_TheOldFirstAddressAndOneNewSecondWayAddressAfterService
title: Two offers on the same two way addresses after the original matched histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: Two offers on the same two way addresses after the original matched histories. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSecondWayReflectionWithAQuarterTurnAndThePermittedContacts

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)

/-- False rereads the first address. True makes it again and rereads it. -/
def front (again : Bool) : Word Fr both both :=
  if again then singleTest false else .single (check true false)

def atFirst (s : St both) (again : Bool) : St both :=
  if again then first s false else s

def atSecond (s : St both) (again : Bool) : St both :=
  after (atFirst s again) false false

def checkTwo (again : Bool) : Word Fr both both :=
  (front again).append (readBoth false false)

def sequence (again : Bool) : W :=
  (hops.append (checkTwo again)).append close

noncomputable def completed (m : Memory) (e again : Bool) : W :=
  (matched m e).append (sequence again)

noncomputable def reached (m : Memory) (e again : Bool) :=
  endRoom (atSecond (joined (ready (atGate m e))) again)

end Seeker.Contact272
