/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_a_policy_that_completes_all_its_tests_cannot_choose_different_answers
title: Every finite policy completing each attempt has the same answer on equal books and marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Every finite policy completing each attempt has the same answer on equal books and marks. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_book_and_all_marks_agree_along_any_two_successful_runs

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

theorem sameAnswer {A : Type} {g : Ctx} (t : Tree A g)
    {x y : St g} (h : agree x y) (a : positive t x) (b : positive t y) :
    answer t x = answer t y := by
  classical
  induction t with
  | leaf => rfl
  | look test yes no ih jh =>
    by_cases q : test (SignInputs.listed y) = true
    · simp only [answer,positive,listed h,if_pos q] at a b ⊢
      exact ih h a b
    · simp only [answer,positive,listed h,if_neg q] at a b ⊢
      exact jh h a b
  | attempt C w yes no ih _ =>
    simp only [positive] at a b
    obtain ⟨z,i⟩ := a.1.1
    obtain ⟨v,j⟩ := b.1.1
    change Executes step w x z at i
    change Executes step w y v at j
    simp only [answer,if_pos a.1,if_pos b.1]
    apply ih _ a.2 b.2
    rw [Origin248.endOf w i,Origin248.endOf w j]
    exact afterWord h i j

end Seeker.Choice273
