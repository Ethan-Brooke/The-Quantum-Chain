/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_alternative_home_test_completes_only_after_remaking_at_the_same_five_key_price
title: Remaking can deliver a new parallel home record on both original trials at five
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Remaking can deliver a new parallel home record on both original trials at five. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_home_pair_has_a_parallel_component_exactly_after_remaking
import Theorems.Thm_APFSeeker_the_alternative_parallel_record_adds_only_one_address_to_the_original_task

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

theorem off (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) : (backHome (closed m e true)).1.1 parallelKey = false := by
  have bk := (either C hc hr m e true).2.1.1
  change (atFirst (cut m e) true).1.1 parallelKey = false
  rw [bk]
  exact Bool.eq_false_iff.mpr (fun h =>
    (by decide : ¬ (parallelKey = Write259.key ∨ parallelKey = slot))
      ((Witness271.book m e parallelKey).mp h))

theorem homeLive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) :
    (backHome (closed m e true)).1.1 parallelKey = false ∧
    (finalRoom m e).1.1 parallelKey = true ∧
    history C hr (src m) (route m e true) (finalRoom m e) testBill 5 := by
  have h := (either C hc hr m e true).2.2
  obtain ⟨make,light⟩ := newEntry _ ((parallelGuard C hc hr m e true).mpr rfl)
  have en : Executes step (route m e true) (src m) (finalRoom m e) :=
    (executes_append step _ _ _ _).mpr ⟨_,h.1,
      (executes_append step _ _ _ _).mpr ⟨_,(freeReturn _).1,make⟩⟩
  have pay := parallelBill C hc hr m e true
  exact ⟨off C hc hr m e,light,en,keptAfter C hr _ h.2.1,pay,
    Relative225.price C _ _ _ en _ pay 5 fifth⟩

end Seeker.Choice273
