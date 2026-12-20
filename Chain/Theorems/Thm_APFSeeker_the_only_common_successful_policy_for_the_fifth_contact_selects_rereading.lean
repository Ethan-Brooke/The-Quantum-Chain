/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_only_common_successful_policy_for_the_fifth_contact_selects_rereading
title: Only rereading uniformly completes the named fifth contact after positive observations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Only rereading uniformly completes the named fifth contact after positive observations. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_policy_that_completes_all_its_tests_cannot_choose_different_answers
import Theorems.Thm_APFSeeker_the_two_actual_service_inputs_agree_at_the_receiving_gate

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

theorem uniform (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (t : Tree Bool both) (p : ∀ e, positive t (cut m e)) :
    (∀ e, InClass C gTwo (src m) ⟨gTwo,completed m e (answer t (cut m e))⟩) ↔
    (∀ e, answer t (cut m e) = false) ∧ 5 ≤ cap C gTwo := by
  have eq := sameAnswer t (paired m) (p true) (p false)
  constructor
  · intro h
    obtain ⟨b,k⟩ := (Contact272.admitted C hc hr m true _).mp (h true)
    have f := b.resolve_right (by decide)
    refine ⟨?_,k⟩
    intro e
    cases e
    · exact eq.symm.trans f
    · exact f
  · rintro ⟨f,k⟩ e
    exact (Contact272.admitted C hc hr m e _).mpr ⟨Or.inl (f e),k⟩

/-- Predictions of what to request, evaluated on the reached state. There is no
assumption that an exploratory attempt resets the state for a later service. -/
theorem noSorting (m : Memory) (t : Tree Bool both)
    (sort : ∀ e, answer t (cut m e) = !e) : ¬ ∀ e, positive t (cut m e) := by
  intro h
  have eq := sameAnswer t (paired m) (h true) (h false)
  rw [sort,sort] at eq
  contradiction

end Seeker.Choice273
