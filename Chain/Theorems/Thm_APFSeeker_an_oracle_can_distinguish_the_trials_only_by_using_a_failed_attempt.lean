/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_an_oracle_can_distinguish_the_trials_only_by_using_a_failed_attempt
title: The failed attempt evaluator can branch on the fifth contact without a negative entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The failed attempt evaluator can branch on the fifth contact without a negative entry. Supplied world and the original typed continuation domain.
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

theorem offered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    InClass C both (cut m e) ⟨both,checkTwo true⟩ ↔
    e = false ∧ calibration both (charge (checkTwo true)) ≤ cap C both := by
  refine and_congr_left fun _ => ⟨?_,?_⟩
  · rintro ⟨z,h⟩
    exact ((Contact272.compare C hc hr m e true z).mp h).1.resolve_left (by decide)
  · exact fun h => ⟨_,(Contact272.compare C hc hr m e true _).mpr ⟨Or.inr h,rfl⟩⟩

theorem oracleAnswers (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (budget : calibration both (charge (checkTwo true)) ≤ cap C both) (e : Bool) :
    answer (oracle C) (cut m e) = (!e) ∧ (positive (oracle C) (cut m e) ↔ e = false) := by
  classical
  cases e <;> simp [oracle,answer,positive,offered C hc hr,budget]

end Seeker.Choice273
