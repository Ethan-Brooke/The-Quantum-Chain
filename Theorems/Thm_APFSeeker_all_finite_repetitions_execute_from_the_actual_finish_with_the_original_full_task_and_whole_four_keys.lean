/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_all_finite_repetitions_execute_from_the_actual_finish_with_the_original_full_task_and_whole_four_keys
title: The original receiver executes every finite number of consecutive flights at the same total address price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Seeker 134 native full-room flight, Seeker 136 reached port and original service, Paper 24 Supplement v1.5 and the original whole-word key union.
statement: Includes both original starting preparations and any count of prior optional knocks. The full original family stays served through all cuts. Futures include reached execution and the complete prefix union.
-/
import Definitions.Def_APFSeeker_SuccessiveUnchangedFlightsFromTheReachedRoom
import Theorems.Thm_APFSeeker_the_original_knock_can_turn_the_incoming_field_before_the_same_four_lap_crossing

set_option autoImplicit false

open APFPaper1.Continuation APFOne
open APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Match128 (finished prepared word key)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
open Seeker.NativeFlight134 (endRoom flight)
namespace Seeker.Repeat137

theorem run (n : ℕ) (x : Room) : Executes step (tail n) x (room n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (executes_append step _ _ _ _).2 ⟨_,ih,NativeFlight134.execute _⟩

theorem chargeTail (n : ℕ) : charge (tail n) = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tail,charge_append,ih,NativeFlight134.freeFlight,Finset.union_empty]

theorem preserves (C : NNReal) (hr : Respects C) (n : ℕ) (x : Room)
    (h : satisfies C hr x) : satisfies C hr (room n x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact NativeFlight134.fullTask C hr false 4 _ (NativeFlight134.fullTask C hr true 4 _ ih)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k n : ℕ) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let t := (act knock)^[k] y
    let z := endRoom t
    let p := (word.append (Knock370.word k)).append flight
    let w := p.append (tail n)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b named83) y ∧
    InClass C gTwo (prepared b named83) Derivation.sameWord.val ∧
    charge Derivation.sameWord.val.2 = keys ∧ satisfies C hr y ∧
    Executes step p x z ∧ satisfies C hr z ∧
    Executes step (tail n) z (room n z) ∧ Executes step w x (room n z) ∧
    satisfies C hr (room n z) ∧ charge w = insert key keys ∧
    (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ v, Executes step u (room n z) v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y t z p w
  obtain ⟨owner,member,serves,allowed,task,_,_,_,prefixRun,firstTask,three,price,_,_,_⟩ :=
    PhaseTest134.named C hc hr b k
  have more := run n z
  have whole := (executes_append step p (tail n) x (room n z)).2 ⟨z,prefixRun,more⟩
  have paid : charge w = insert key keys := by
    change charge (p.append (tail n)) = _
    rw [charge_append,chargeTail,Finset.union_empty]
    exact price
  have size : calibration gTwo (charge w) = 4 := by
    rw [paid,← Run128.chargeAll]
    exact Run128.sizeAll
  refine ⟨owner,member,serves,allowed,three,task,prefixRun,firstTask,more,whole,preserves C hr n z firstTask,paid,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ v, Executes step w x v) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro j u
    rw [← paid]
    exact Close124.fitsAfter C w whole u

end Seeker.Repeat137
