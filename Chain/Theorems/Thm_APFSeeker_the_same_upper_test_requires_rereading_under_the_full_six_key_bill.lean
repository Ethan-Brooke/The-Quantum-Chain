/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_same_upper_test_requires_rereading_under_the_full_six_key_bill
title: The identical extra test admits precisely rereading with the full six key history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The identical extra test admits precisely rereading with the full six key history. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_positive_upper_make_and_reread_restore_the_full_task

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

theorem denied (x : St both) (z : Room)
    (r : Executes step ((singleTest true).append close) (atSecond x true) z) :
    False := by
  obtain ⟨_,⟨_,⟨u,_⟩,_⟩,_⟩ := (executes_append step (singleTest true) close _ _).mp r
  exact gone x u

theorem upperIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e again : Bool) :
    InClass C gTwo (src m) ⟨gTwo,upper m e again⟩ ↔
      again = false ∧ 6 ≤ cap C gTwo := by
  cases again
  · exact (upperLive C hc hr m e).2.2.2.2.2.2.1.trans (and_iff_right rfl).symm
  · constructor
    · rintro ⟨⟨z,t⟩,_⟩
      change Executes step ((throughTwo m e true).append ((singleTest true).append close)) (src m) z at t
      obtain ⟨v,a,b⟩ := (executes_append step (throughTwo m e true) _ _ _).mp t
      obtain ⟨_,rfl⟩ := (throughTwoIff C hc hr m e true v).mp a
      exact (denied (cut m e) z b).elim
    · rintro ⟨h,_⟩
      contradiction

end Seeker.Choice273
