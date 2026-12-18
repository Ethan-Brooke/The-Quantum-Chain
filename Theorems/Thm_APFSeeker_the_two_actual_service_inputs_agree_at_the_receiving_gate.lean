/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_two_actual_service_inputs_agree_at_the_receiving_gate
title: The reached states agree and the second contact detects loss on the projected trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The reached states agree and the second contact detects loss on the projected trial. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_book_and_all_marks_agree_along_any_two_successful_runs
import Theorems.Thm_APFSeeker_both_reusing_choices_keep_the_full_task_and_four_key_history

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

theorem paired (m : Memory) : agree (cut m true) (cut m false) := by
  obtain ⟨_,_,a,b⟩ := Witness271.sameKept m
  have h : agree (ready (atGate m true)) (ready (atGate m false)) := ⟨a.symm,b.symm⟩
  exact afterWord h (freeHops _).2.2.2.2.1 (freeHops _).2.2.2.2.1

theorem fieldChanges (s : St both) (a : runs (takeSide false false) s)
    (b : runs (takeSide false false) (first s false) ↔ true = false) :
    (atFirst s true).1.2 ≠ (atFirst s false).1.2 := by
  intro h
  apply (by decide : ¬ true = false)
  apply b.mp
  change TwoWaysGrid.openSecondAt (pos false) false (atFirst s true).1.2
  rw [h]
  exact a

theorem physicalDifference (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    (atFirst (cut m true) true).1.2 ≠ (atFirst (cut m true) false).1.2 := by
  obtain ⟨_,_,_,a,b⟩ := contacts C hc hr m true
  exact fieldChanges _ a b

end Seeker.Choice273
