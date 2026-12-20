/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_upper_record_is_new_and_the_exact_sixth_address
title: The extra upper contact adds exactly one new address to the whole history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The extra upper contact adds exactly one new address to the whole history. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheUpperTestBeforeClosingTheTwoContacts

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

open Seeker.Fork240 (key)

theorem newKey : key true true ∉ Fork240.five false false := by
  rw [Fork240.five,Finset.mem_insert,Fork240.four,Finset.mem_insert]
  exact fun h => h.elim (by intro e; cases e) (fun u =>
    u.elim (by decide) (Fork240.fresh true true).1)

theorem six : calibration gTwo sixth = 6 := by
  have t := (Fork240.counts false false).2
  change ((Fork240.five false false).card : NNReal) = 5 at t
  change ((insert (key true true) (Fork240.five false false)).card : NNReal) = 6
  rw [Finset.card_insert_of_notMem newKey]
  push_cast
  rw [t]
  norm_num

theorem sixBill (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (e again : Bool) : charge (upper m e again) = sixth := by
  rw [upper,throughTwo,charge_append,charge_append,charge_append,
    (bothOrders C hc hr m e).2.2.1,(freeHops (ready (atGate m e))).2.2.2.2.2,
    Finset.union_empty,Contact272.sameCharge,charge_append,Fork240.chargeOnce,
    (finish Fork240.here).2,Finset.union_empty]
  change Fork240.four false ∪ {key false false,key true false} ∪ {key true true} = _
  ext r
  simp only [sixth,Fork240.five,Fork240.four,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
  tauto

end Seeker.Choice273
