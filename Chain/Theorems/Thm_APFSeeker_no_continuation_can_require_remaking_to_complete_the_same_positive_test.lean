/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_no_continuation_can_require_remaking_to_complete_the_same_positive_test
title: No shared subsequent positive word can require remaking after the fixed second contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: No shared subsequent positive word can require remaking after the fixed second contact. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_diagonal_comparison_reaches_both_actual_closing_states
import Theorems.Thm_APFSeeker_positive_decisions_on_either_component_remain_possible_on_the_full_field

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

theorem paidFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (mode : Bool) {g : Ctx} (v : Word Fr gTwo g) :
    charge ((completed m (!mode) mode).append v) =
      charge ((completed m false false).append v) ∧
    (InClass C gTwo (src m) ⟨g,(completed m (!mode) mode).append v⟩ →
      InClass C gTwo (src m) ⟨g,(completed m false false).append v⟩) := by
  have q : (!mode) = false ∨ mode = false := by cases mode <;> simp
  have short := (Contact272.live C hc hr m (!mode) mode q.symm).2.2.2
  have full := (Contact272.live C hc hr m false false (Or.inl rfl)).2.2.2
  refine ⟨?_,?_⟩
  · rw [charge_append,charge_append,short.2.2.1,full.2.2.1]
  · rw [short.2.2.2.2.2 v,full.2.2.2.2.2 v]
    rintro ⟨⟨z,r⟩,cost⟩
    obtain ⟨u,a,_⟩ := follow v (onArrival C hc hr m mode) r
    exact ⟨⟨u,a⟩,cost⟩

theorem taskFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (mode : Bool) (v : W) (z : Room)
    (run : Executes step v (reached m (!mode) mode) z) (task : satisfies C hr z) :
    ∃ u, Executes step v (reached m false false) u ∧ shadow u z ∧ satisfies C hr u := by
  obtain ⟨u,h,k⟩ := follow v (onArrival C hc hr m mode) run
  exact ⟨u,h,k,keptTask C hr z u task (congrFun k.1.1 _) k.1.2⟩

theorem nextDecision (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (mode : Bool) {A : Type} (t : Tree A gTwo)
    (ok : positive t (reached m (!mode) mode)) :
    positive t (reached m false false) ∧
    answer t (reached m false false) = answer t (reached m (!mode) mode) :=
  transportPositive t (onArrival C hc hr m mode) ok

end Seeker.Choice273
