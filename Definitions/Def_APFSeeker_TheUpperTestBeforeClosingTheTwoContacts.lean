/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_TheUpperTestBeforeClosingTheTwoContacts
title: A fixed upper contact added before closure after the same two earlier contacts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: A fixed upper contact added before closure after the same two earlier contacts. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheReachedChoiceAndCompletedObservations

set_option autoImplicit false

namespace Seeker.Choice273

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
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
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

noncomputable def throughTwo (m : Memory) (e again : Bool) : Word Fr gTwo both :=
  ((matched m e).append hops).append (checkTwo again)

noncomputable def upper (m : Memory) (e again : Bool) : W :=
  (throughTwo m e again).append ((singleTest true).append close)

noncomputable def sixth : Finset (Rec gTwo) :=
  insert (Fork240.key true true) (Fork240.five false false)

noncomputable def upperEnd (m : Memory) (e : Bool) : Room :=
  endRoom (first (atSecond (cut m e) false) true)

end Seeker.Choice273
