/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_chosen_contacts_reach_the_exact_state_before_the_upper_check
title: The two earlier contacts reach their actual state before any upper check
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The two earlier contacts reach their actual state before any upper check. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_has_one_uniform_positive_choice_at_the_same_whole_price
import Theorems.Thm_APFSeeker_the_upper_test_works_after_rereading_and_fails_after_remaking
import Theorems.Thm_APFSeeker_the_upper_record_is_new_and_the_exact_sixth_address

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

theorem throughTwoIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e again : Bool) (z : St both) :
    Executes step (throughTwo m e again) (src m) z ↔
    (again = false ∨ e = false) ∧ z = atSecond (cut m e) again := by
  have v : Executes step ((matched m e).append hops) (src m) (cut m e) :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(bothOrders C hc hr m e).1,(freeHops _).2.2.2.2.1⟩
  rw [throughTwo,executes_append]
  constructor
  · rintro ⟨w,p,q⟩
    have eq : w = cut m e :=
      (Pair083.reached83 _ p).symm.trans (Pair083.reached83 _ v)
    subst w
    exact (Contact272.compare C hc hr m e again z).mp q
  · exact fun h => ⟨_,v,(Contact272.compare C hc hr m e again z).mpr h⟩

end Seeker.Choice273
