/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_positive_decisions_on_either_component_remain_possible_on_the_full_field
title: Every completed policy branch on a component also completes on the full field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Every completed policy branch on a component also completes on the full field. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_word_running_on_the_selected_diagonal_runs_on_the_full_field
import Theorems.Thm_APFSeeker_a_policy_that_completes_all_its_tests_cannot_choose_different_answers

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

theorem transportPositive {A : Type} {g : Ctx} (t : Tree A g)
    {x y : St g} (r : shadow x y) (ok : positive t y) :
    positive t x ∧ answer t x = answer t y := by
  suffices q : positive t x from ⟨q,sameAnswer t r.1 q ok⟩
  induction t with
  | leaf => trivial
  | look test yes no ih jh =>
    by_cases q : test (SignInputs.listed y) = true
    · simp only [positive,listed r.1,if_pos q] at ok ⊢
      exact ih r ok
    · simp only [positive,listed r.1,if_neg q] at ok ⊢
      exact jh r ok
  | attempt C w yes no ih _ =>
    simp only [positive] at ok ⊢
    obtain ⟨v,a⟩ := ok.1.1
    change Executes step w y v at a
    obtain ⟨u,e,f⟩ := follow w r a
    refine ⟨⟨⟨u,e⟩,ok.1.2⟩,ih ?_ ok.2⟩
    rw [Origin248.endOf w e,Origin248.endOf w a]
    exact f

end Seeker.Choice273
