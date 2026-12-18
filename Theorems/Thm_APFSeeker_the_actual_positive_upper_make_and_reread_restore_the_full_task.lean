/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_actual_positive_upper_make_and_reread_restore_the_full_task
title: The actual fresh upper make and its reread close with every carried task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The actual fresh upper make and its reread close with every carried task. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_chosen_contacts_reach_the_exact_state_before_the_upper_check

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

theorem freshUpper (x : St both) (a : x.1.1 (entry true true) = false) :
    (atSecond x false).1.1 (entry true true) = false := by
  change Function.update x.1.1 (entry false false) true (entry true true) = false
  rw [Function.update_of_ne (by intro eq; cases eq)]
  exact a

theorem fullTask (C : NNReal) (hr : Respects C) (s : St both)
    (t : satisfies C hr (endRoom s)) : satisfies C hr (endRoom (first s true)) :=
  keptTask C hr (endRoom s) (endRoom (first s true)) t (notPair s true true) rfl

theorem upperLive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    let s := atSecond (cut m e) false
    s.1.1 (entry true true) = false ∧
    (upperEnd m e).1.1 (entry true true) = true ∧
    history C hr (src m) (upper m e false) (upperEnd m e) sixth 6 := by
  intro s
  have en : Executes step (upper m e false) (src m) (upperEnd m e) :=
    (executes_append step _ _ _ _).mpr
      ⟨s,(throughTwoIff C hc hr m e false _).mpr ⟨Or.inl rfl,rfl⟩,
        (executes_append step _ _ _ _).mpr
          ⟨_,firstRun s true (still C hc hr m e),(finish _).1⟩⟩
  have task := fullTask C hr s (Contact272.live C hc hr m e false (Or.inl rfl)).2.2.2.2.1
  have paid := sixBill C hc hr m e false
  refine ⟨?_,keeps s true true,en,task,paid,Relative225.price C _ _ _ en _ paid 6 six⟩
  apply freshUpper (cut m e)
  exact Bool.eq_false_iff.mpr (fun h =>
    (by decide : ¬ (entry true true = Write259.key ∨ entry true true = slot))
      ((Witness271.book m e (entry true true)).mp h))

end Seeker.Choice273
