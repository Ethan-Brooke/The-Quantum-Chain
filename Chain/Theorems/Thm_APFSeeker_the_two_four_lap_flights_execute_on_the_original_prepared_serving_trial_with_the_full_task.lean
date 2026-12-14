/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_two_four_lap_flights_execute_on_the_original_prepared_serving_trial_with_the_full_task
title: Four full laps in each coordinate after original B06 service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 24 Supplement v1.5, Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original trace and signed preparation 128.
statement: The native word executes at the reached finish, keeps the complete carried family, and uses the four addresses of the prepared service. Future suffixes are charged against all four.
-/
import Definitions.Def_APFSeeker_TheNativeRepeatedLapsAndTheReachedRoomOfThePreparedCrossing
import Theorems.Thm_APFSeeker_the_original_served_joint_admits_both_local_field_laps_and_requires_two_product_terms

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
open Seeker.Match128 (finished prepared word key)
open Seeker.FieldLap130 (lap afterLap)
namespace Seeker.NativeFlight134

theorem runs (side : Bool) (n : ℕ) (x : Room) :
    Executes step (segment side n) x (advance side n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (executes_append step _ _ _ _).2 ⟨_,ih,FieldLap130.run side _⟩

theorem noNewKey (side : Bool) (n : ℕ) : charge (segment side n) = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [segment,charge_append,ih,FieldLap130.cost,Finset.union_empty]

theorem fullTask (C : NNReal) (hr : Respects C) (side : Bool) (n : ℕ)
    (x : Room) (met : satisfies C hr x) : satisfies C hr (advance side n x) := by
  induction n with
  | zero => exact met
  | succ n ih => exact FieldLap130.task C hr side _ ih

theorem execute (x : Room) : Executes step flight x (endRoom x) :=
  (executes_append step _ _ _ _).2 ⟨_,runs true 4 x,runs false 4 _⟩

theorem freeFlight : charge flight = ∅ := by
  rw [flight,charge_append,noNewKey,noNewKey,Finset.union_empty]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let z := endRoom y
    let w := word.append flight
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b named83) y ∧
    InClass C gTwo (prepared b named83) Derivation.sameWord.val ∧
    satisfies C hr y ∧ Executes step flight y z ∧
    Executes step w x z ∧ satisfies C hr z ∧
    charge Derivation.sameWord.val.2 = keys ∧ charge w = insert key keys ∧
    (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (v : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append v⟩ ↔
      (∃ t, Executes step v z t) ∧ calibration gTwo (insert key keys ∪ charge v) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨own,member,_,serve,ad,_,met,ran,originalCharge,paid,_,_,_⟩ :=
    Run128.served C hc hr b named83 (Match128.firstOpen128 b named83) (Match128.pairOpen128 b named83)
  have whole : Executes step w x z := (executes_append step word flight x z).2 ⟨y,ran,execute y⟩
  have same : charge w = charge word := by
    change charge (word.append flight) = _
    rw [charge_append,freeFlight,Finset.union_empty]
  have size : calibration gTwo (charge w) = 4 := by rw [same]; exact Run128.sizeAll
  refine ⟨own,member,serve,ad,met,execute y,whole,fullTask C hr false 4 _ (fullTask C hr true 4 y met),
    originalCharge,same.trans paid,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro j v
    rw [← paid,← same]
    exact Close124.fitsAfter C w whole v

end Seeker.NativeFlight134
