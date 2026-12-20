/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_even_the_failure_oracle_needs_a_contact_outside_the_first_way
title: Even the failed attempt oracle needs a contact outside the first way and original pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Even the failed attempt oracle needs a contact outside the first way and original pair. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFirstContactsOfAnAttemptTree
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

open Seeker.Contact272 (inside related allWords)

theorem restrictedAnswer {A : Type} {g : Ctx} (t : Tree A g)
    {x y : St g} (h : related (g:=g) g.1.2 x y) (r : restricted t) :
    answer t x = answer t y := by
  classical
  induction t with
  | leaf => rfl
  | look test yes no ih jh =>
    simp only [restricted] at r
    have bothSee := listed (x:=x) (y:=y) ⟨h.1,h.2.1⟩
    simp only [answer,bothSee,ih h r.1,jh h r.2]
  | attempt C w yes no ih jh =>
    simp only [restricted] at r
    have z := allWords w _ _ r.1 h
    have u : InClass C _ x ⟨_,w⟩ ↔ InClass C _ y ⟨_,w⟩ :=
      and_congr_left fun _ => z.1
    by_cases p : InClass C _ x ⟨_,w⟩
    · obtain ⟨v,a⟩ := p.1
      obtain ⟨s,b⟩ := (u.mp p).1
      change Executes step w x v at a
      change Executes step w y s at b
      simp only [answer,if_pos p,if_pos (u.mp p),Origin248.endOf w a,Origin248.endOf w b]
      exact ih (z.2 _ _ a b) r.2.1
    · simp only [answer,if_neg p,if_neg (mt u.mpr p)]
      exact jh h r.2.2

theorem oldContacts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {A : Type} (t : Tree A both) (r : restricted t) :
    answer t (cut m true) = answer t (cut m false) := by
  have pay : inside (charge hops) := by
    rw [(freeHops (ready (atGate m true))).2.2.2.2.2]
    simp [inside]
  have h := (Contact272.actual C hc hr m).2
  exact restrictedAnswer t ((allWords hops _ _ pay h).2 _ _
    (freeHops _).2.2.2.2.1 (freeHops _).2.2.2.2.1) r

end Seeker.Choice273
