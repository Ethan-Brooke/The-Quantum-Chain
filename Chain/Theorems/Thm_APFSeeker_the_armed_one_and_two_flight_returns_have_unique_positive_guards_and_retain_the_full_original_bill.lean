/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_armed_one_and_two_flight_returns_have_unique_positive_guards_and_retain_the_full_original_bill
title: The two armed return trials have exactly one admitted guard and a complete original service bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: From a successful original word ending with the two prescribed mark readings, the matching native guard returns the full task, book, marks and continuation readings with exactly the three original keys for one or two marked flights.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_native_guard_of_an_armed_one_or_two_flight_cut_accepts_exactly_its_reached_orientation
import Theorems.Thm_APFSeeker_two_flights_and_the_home_writer_return_each_successful_original_finish_up_to_its_nonzero_gain

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Price086 (bill86)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102 order102)
open Seeker.Return (satisfies)

namespace Seeker.ParityControl105

/-- The native order returns to the predecessor up to the exact nonzero home gain. -/
theorem orderedReturn {x y : Room} (run : Executes step sameWord.val.2 x y) (b : Bool) :
    Executes step (order102 b) (room101 (previous102 b+1) y)
      (state zeroGain (room101 (previous102 b) y)) := by
  have capture := Home100.captureTwo run
  cases b
  · exact (executes_append step _ _ _ _).2 ⟨room101 2 y,
      (lapRuns91 _ _).1.2 (nextFlight 1 y).symm,_,capture,rfl⟩
  · refine (executes_append step _ _ _ _).2 ⟨state zeroGain y,⟨_,capture,rfl⟩,
      (lapRuns91 _ _).1.2 ?_⟩
    exact congrArg (fun F => ((y.1.1,F),y.2)) (Home100.scaleLap zeroGain y.1.2).symm

/-- Either candidate uses only the existing charged keys, including the native wire and writer. -/
theorem wholeCost (b a : Bool) : charge (guardedWhole b a) = keys := by
  have free : charge flightWord91 = ∅ := (lapRuns91 (APFOne.occTwo site) (APFOne.occTwo site)).2
  have swap : charge swapWord ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators swapWire)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Seeker.Dispatch.wireCost _
  have read : charge (Word.single (writer site)) ⊆ keys := by
    have old : keptFrag gTwo gTwo gTwo (writer site) ∪ charge (pKeepTwo site).val.2 = keys :=
      bill_at_every_phase 0 site
    change keptFrag gTwo gTwo gTwo (writer site) ∪ ∅ ⊆ keys
    rw [Finset.union_empty,←old]
    exact Finset.subset_union_left
  change charge (Seeker.Coupling.trial.append ((laps b).append (guardedTail a))) = keys
  rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_left]
  cases a <;> cases b <;>
    simp [laps,lap,guardedTail,guardWord,prep,order102,charge_append,free,swap,read,
      show charge test = ∅ from rfl,show charge (Word.nil gTwo) = ∅ from rfl,
      Finset.union_subset_iff]

/-- Only the matching positive read admits the whole candidate from the same original launch.
The typed hypotheses fix an already armed original serving finish and the two possible flight counts.
The matching return preserves the full service task, literal marks and book, all predecessor continuation
readings and the whole three-key bill. The formal charges include wrong candidates even when they fail. -/
theorem uniqueGuardedTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (run : Executes step sameWord.val.2 x y) (_ad : InClass C gTwo x sameWord.val)
    (_task : satisfies C hr y) (ready : armed y) (b action : Bool) :
    let z := state zeroGain (room101 (previous102 b) y)
    (InClass C gTwo x ⟨gTwo,guardedWhole b action⟩ ↔ action=b) ∧
    Executes step (guardedWhole b b) x z ∧ satisfies C hr z ∧ z.2=y.2 ∧ z.1.1=y.1.1 ∧
    InClass C gTwo z = InClass C gTwo (room101 (previous102 b) y) ∧
    charge (guardedWhole b action) = keys ∧ ∀ ε, bill86 ε (guardedWhole b action) = 3*ε := by
  intro z
  have prepare := beforeTest b (atCut b y)
  rw [readyRoom] at prepare
  have guardRun : Executes step (guardWord b) (atCut b y) (room101 (previous102 b+1) y) :=
    (executes_append step _ _ _ _).2 ⟨_,prepare,_,⟨ready.1,rfl⟩,rfl⟩
  have whole : Executes step (guardedWhole b b) x z :=
    (executes_append step _ _ _ _).2 ⟨_,run,(executes_append step _ _ _ _).2
      ⟨_,runLaps b y,(executes_append step _ _ _ _).2 ⟨_,guardRun,orderedReturn run b⟩⟩⟩
  have gain : zeroGain ≠ (0,0) := by decide
  have met := Home100.taskOnFlight C hr run (previous102 b)
  have transported : satisfies C hr z := by
    unfold satisfies Seeker.Return.cls at met ⊢
    dsimp only [z]
    rw [CornerScalar.physical C zeroGain gain]
    exact met
  refine ⟨⟨?_,?_⟩,whole,transported,rfl,rfl,CornerScalar.profile C zeroGain gain _,
    wholeCost b action,priced97 _ (wholeCost b action)⟩
  · rintro ⟨⟨finish,full⟩,_⟩
    obtain ⟨s,serve,rest⟩ := (executes_append step _ _ _ _).1 full
    have atY := (Seeker.Pair083.reached83 _ serve).symm.trans (Seeker.Pair083.reached83 _ run)
    subst s
    obtain ⟨q,forward,tail⟩ := (executes_append step _ _ _ _).1 rest
    have atQ := (Seeker.Pair083.reached83 _ forward).symm.trans (Seeker.Pair083.reached83 _ (runLaps b y))
    subst q
    obtain ⟨w,guard,_⟩ := (executes_append step _ _ _ _).1 tail
    exact (guardIff b action y ready).1 ⟨w,guard⟩
  · intro matchArm
    subst action
    refine ⟨⟨_,whole⟩,?_⟩
    change calibration gTwo (charge (guardedWhole b b)) ≤ _
    rw [wholeCost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.ParityControl105

