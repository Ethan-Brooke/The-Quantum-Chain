/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_one_counted_four_lap_crossing_has_both_phase_responses_on_the_original_prepared_receiver
title: Two simultaneous ports and a fixed-port phase test on the named B06 receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 24 Supplement v1.5, Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original trace and signed preparation 128.
statement: The executed word gives both counted signed readings in one field. An optional native input turn gives an independent test at the identical fixed port, with full service and whole cost in both cases.
-/
import Theorems.Thm_APFSeeker_the_original_knock_can_turn_the_incoming_field_before_the_same_four_lap_crossing
import Theorems.Thm_APFSeeker_the_original_four_lap_field_transfer_has_the_signed_link_gain
import Theorems.Thm_APFSeeker_the_two_four_lap_routes_count_the_signed_crossing_before_any_output_is_read
import Theorems.Thm_APFSeeker_a_nonzero_input_and_its_quarter_turn_determine_any_additive_gaussian_response

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Match128 (finished prepared word key)
open Seeker.Dispatch (keys)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
open Seeker.NativeFlight134 (endRoom flight number)
open Seeker.RouteCount134 (oriented census total)
open APFOccupant.AnyRings (numN)
namespace Seeker.CountedCrossing134

theorem measuredPair :
    let y := finished false named83
    let z := endRoom y
    Field134.port z.1.2 = (-1024,-512) ∧ Field134.portI z.1.2 = (512,-1024) := by
  dsimp only
  rw [PhaseTest134.reachedField,PhaseTest134.originalInput]
  exact Field134.twoPorts 8 (-8) 8 8

theorem turnedPair :
    let y := act knock (finished false named83)
    let z := endRoom y
    Field134.port z.1.2 = (512,-1024) ∧ Field134.portI z.1.2 = (1024,512) := by
  dsimp only
  rw [PhaseTest134.reachedField,PhaseTest134.turnedInput]
  exact Field134.twoPorts 8 8 (-8) 8

/-- The whole execution, the task and bill, and the two signed coordinates
of its actual reached field. The flag chooses whether the preflight native
knock is executed. The pickup and subsequent flight are fixed. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (turn : Bool) :
    let k : ℕ := if turn then 1 else 0
    let x := FirstPairRecord.start site false named83
    let y := finished false named83
    let t := (act knock)^[k] y
    let z := endRoom t
    let w := (word.append (Knock370.word k)).append flight
    let q : GaussianInt := if turn then ⟨8,8⟩ else ⟨8,-8⟩
    let a := numN (oriented census) 0
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared false named83) y ∧
    InClass C gTwo (prepared false named83) Derivation.sameWord.val ∧
    satisfies C hr y ∧ Executes step (Knock370.word k) y t ∧ satisfies C hr t ∧
    Executes step flight t z ∧ Executes step w x z ∧ satisfies C hr z ∧
    charge Derivation.sameWord.val.2 = keys ∧ charge w = insert key keys ∧
    (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) ∧
    a = ⟨-32,-96⟩ ∧ number (Field134.port z.1.2) = a*q ∧
    number (Field134.portI z.1.2) = a*((⟨0,1⟩ : GaussianInt)*q) := by
  intro k x y t z w q a
  obtain ⟨own,member,serve,ad,met,turnRun,kept,fly,whole,settled,three,paid,bill,fit,future⟩ :=
    PhaseTest134.named C hc hr false k
  have scalar : a = ⟨-32,-96⟩ :=
    RouteCount134.originalWayNumber.trans RouteCount134.sourceCount.1
  refine ⟨own,member,serve,ad,met,turnRun,kept,fly,whole,settled,three,paid,bill,fit,@future,scalar,?_⟩
  rw [scalar]
  cases turn
  · change number (Field134.port (endRoom (finished false named83)).1.2) = _ ∧
      number (Field134.portI (endRoom (finished false named83)).1.2) = _
    rw [measuredPair.1,measuredPair.2]
    decide
  · change number (Field134.port (endRoom (act knock (finished false named83))).1.2) = _ ∧
      number (Field134.portI (endRoom (act knock (finished false named83))).1.2) = _
    rw [turnedPair.1,turnedPair.2]
    decide

/-- The same output port, tested with the two native input settings. -/
theorem identifies (f : GaussianInt →+ GaussianInt)
    (h : f ⟨8,-8⟩ = number (Field134.port (endRoom (finished false named83)).1.2))
    (ht : f ⟨8,8⟩ = number (Field134.port (endRoom (act knock (finished false named83))).1.2)) :
    f = AddMonoidHom.mulLeft (numN (oriented census) 0) := by
  rw [RouteCount134.originalWayNumber,RouteCount134.sourceCount.1]
  apply TurnReading133.multiplierDeterminedByTwoInputs f ⟨8,-8⟩ _ (by decide)
  · rw [h,measuredPair.1]
    decide
  · change f ⟨8,8⟩ = _
    rw [ht,turnedPair.1]
    decide

/-- Equal input real parts give different actual outputs at one fixed port. -/
theorem noRealInputOnly :
    ¬ ∃ g : ℤ → GaussianInt,
      g (⟨8,-8⟩ : GaussianInt).re = number (Field134.port (endRoom (finished false named83)).1.2) ∧
      g (⟨8,8⟩ : GaussianInt).re = number (Field134.port (endRoom (act knock (finished false named83))).1.2) := by
  rw [measuredPair.1,turnedPair.1]
  rintro ⟨g,h,k⟩
  exact (by decide : number (-1024,-512) ≠ number (512,-1024)) (h.symm.trans k)

end Seeker.CountedCrossing134
