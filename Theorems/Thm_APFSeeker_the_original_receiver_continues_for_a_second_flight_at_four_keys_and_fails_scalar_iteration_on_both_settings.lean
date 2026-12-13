/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_the_original_receiver_continues_for_a_second_flight_at_four_keys_and_fails_scalar_iteration_on_both_settings
title: The two actual trials continue from the first finish and fail the iterated port rule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Seeker 134 native full-room flight, Seeker 136 reached port and original service, Paper 24 Supplement v1.5 and the original whole-word key union.
statement: This is the complete unfiltered 48-tick trial on both original preparations. The port-value comparison and full task and budget guards belong to those same runs.
-/
import Theorems.Thm_APFSeeker_all_finite_repetitions_execute_from_the_actual_finish_with_the_original_full_task_and_whole_four_keys
import Theorems.Thm_APFSeeker_the_two_named_reached_rooms_give_the_second_flight_port_readings

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys)
open Seeker.Match128 (word prepared finished key)
open Seeker.Pair083 (named83)
open Seeker.NativeFlight134 (endRoom flight number)
open Seeker.Field134 (port)
open Seeker.Return (satisfies)
namespace Seeker.Repeat137

theorem twoTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (turned : Bool) :
    let k : ℕ := if turned then 1 else 0
    let x := FirstPairRecord.start site false named83
    let y := finished false named83
    let t := (act knock)^[k] y
    let z := endRoom t
    let w := ((word.append (Knock370.word k)).append flight).append (tail 1)
    let q : GaussianInt := if turned then ⟨8,8⟩ else ⟨8,-8⟩
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared false named83) y ∧
    InClass C gTwo (prepared false named83) Derivation.sameWord.val ∧
    charge Derivation.sameWord.val.2 = keys ∧ satisfies C hr y ∧
    Executes step flight z (endRoom z) ∧ Executes step w x (endRoom z) ∧
    satisfies C hr z ∧ satisfies C hr (endRoom z) ∧
    (port (endRoom z).1.2 = if turned then (-4608,-96768) else (-96768,4608)) ∧
    number (port (endRoom z).1.2) ≠ (⟨-32,-96⟩ : GaussianInt)^2 * q ∧
    charge w = insert key keys ∧ (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ v, Executes step u (endRoom z) v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro k x y t z w q
  obtain ⟨own,member,serve,ad,three,task,_,firstTask,_,ran,lastTask,paid,bill,fit,future⟩ :=
    named C hc hr false k 1
  have coord : port (endRoom z).1.2 = if turned then (-4608,-96768) else (-96768,4608) := by
    cases turned
    · exact Field137.measured
    · exact Field137.turned
  refine ⟨own,member,serve,ad,three,task,NativeFlight134.execute z,ran,firstTask,lastTask,coord,?_,paid,bill,fit,@future⟩
  rw [coord]
  cases turned <;> decide

end Seeker.Repeat137
