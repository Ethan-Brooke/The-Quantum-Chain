/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_two_native_guards_return_the_named_joint_with_its_original_protocol_and_full_future_bill
title: The two armed guards return the named original joint and preserve its future bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: On the original flat launch with the specified interior mark reading, the native service establishes both guard readings. The matching complete trial is executable and admitted; every subsequent admitted word must run from the real finish and fit the entire union of addresses.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_armed_one_and_two_flight_returns_have_unique_positive_guards_and_retain_the_full_original_bill
import Theorems.Thm_APFSeeker_a_suffix_after_a_reached_three_key_history_runs_from_its_finish_and_counts_the_spent_keys

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish flatWrite)
open Seeker.Order102 (previous102)
open Seeker.Orbit101 (room101)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.ParityControl105

/-- The ordinary keeper makes the listed cell positive and retains the supplied
interior cell reading on the original service finish. -/
theorem armedOnNamedFinish (m : Seeker.Contact.Memory) (h : value (m.2 0)=false) :
    armed (flatFinish m) := by
  refine ⟨?_,h⟩
  change value (drawCell twoModulators.dims (flatWrite m).2
    (.beside (embed (marksAt twoModulators Finset.univ 0)) (.var 0))) = true
  have stated : marksAt twoModulators Finset.univ 0 = marked := by
    simp [marksAt,APFMark.Listed.marksAt]
  rw [stated]
  rfl

/-- Both candidates are tried against the original service, with no change to its family,
protocol or keys. The return request, initial raw reading and forward flight count are supplied.
Future words run from the returned room and pay the union with the complete preceding bill. -/
theorem namedGuardedTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side b a : Bool)
    (m : Seeker.Contact.Memory) (ready : value (m.2 0)=false) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    let z := state zeroGain (room101 (previous102 b) y)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧
    (InClass C gTwo x ⟨gTwo,guardedWhole b a⟩ ↔ a=b) ∧
    Executes step (guardedWhole b b) x z ∧ satisfies C hr z ∧ z.2=y.2 ∧ z.1.1=y.1.1 ∧
    InClass C gTwo z = InClass C gTwo (room101 (previous102 b) y) ∧
    charge (guardedWhole b b) = keys ∧ (∀ ε, bill86 ε (guardedWhole b b)=3*ε) ∧
    ∀ {t : APFOne.Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(guardedWhole b b).append u⟩ ↔
      (∃ v, Executes step u z v) ∧ APFOne.calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x y z
  obtain ⟨_,present,_,member,_,_,_,ad,run,_,met⟩ := Seeker.Pair083.occupied83 C hc hr side m
  obtain ⟨matchArm,go,full,marks,book,compare,_,_⟩ :=
    uniqueGuardedTrial C hc hr x y run ad met (armedOnNamedFinish m ready) b a
  have bill := wholeCost b b
  exact ⟨present,member,ad,run,matchArm,go,full,marks,book,compare,bill,
    Seeker.Service097.priced97 _ bill,fun u => Seeker.Ring109.suffixAfterThreeKeys C _ go bill u⟩

end Seeker.ParityControl105
