/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_same_budget_can_require_opposite_choices_on_the_same_preparation
title: Two fixed requests on one projected trial require opposite choices at the same price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Two fixed requests on one projected trial require opposite choices at the same price. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_alternative_home_test_completes_only_after_remaking_at_the_same_five_key_price
import Theorems.Thm_APFSeeker_the_same_upper_test_requires_rereading_under_the_full_six_key_bill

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

theorem needsMake (x : Room) (z : Room)
    (r : Executes step (returnFlight.append parallelTest) x z) :
    runs parallelMake (backHome x) := by
  obtain ⟨v,j,u⟩ := (executes_append step _ _ _ _).mp r
  have eq : v = backHome x := (Pair083.reached83 _ j).symm.trans
    (Pair083.reached83 _ (freeReturn x).1)
  subst v
  obtain ⟨_,⟨p,_⟩,_⟩ := u
  exact p

theorem homeIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e a : Bool) :
    InClass C gTwo (src m) ⟨gTwo,route m e a⟩ ↔ a = true ∧ 5 ≤ cap C gTwo := by
  constructor
  · intro h
    obtain ⟨z,t⟩ := h.1
    have endRun := (Start256.splitAfter (either C hc hr m e a).2.2.1
      (returnFlight.append parallelTest) z).mp t
    have p := (parallelGuard C hc hr m e a).mp (needsMake _ _ endRun)
    subst a
    exact ⟨rfl,(homeLive C hc hr m e).2.2.2.2.2.2.1.mp h⟩
  · rintro ⟨rfl,q⟩
    exact (homeLive C hc hr m e).2.2.2.2.2.2.1.mpr q

theorem opposite (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (room : 5 ≤ cap C gTwo) (a : Bool) :
    (InClass C gTwo (src m) ⟨gTwo,completed m true a⟩ ↔ a = false) ∧
    (InClass C gTwo (src m) ⟨gTwo,route m true a⟩ ↔ a = true) := by
  rw [Contact272.admitted C hc hr,homeIff C hc hr]
  simp [room]

end Seeker.Choice273
