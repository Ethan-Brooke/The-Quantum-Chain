/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_native_guard_of_an_armed_one_or_two_flight_cut_accepts_exactly_its_reached_orientation
title: The native cell guard accepts exactly the orientation reached on the armed trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: The two raw cells exchange on each forward flight. The candidate tests listed cell zero on the full reached room and is executable precisely at its own cut.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheArmedOneAndTwoFlightWordsOfTheOriginalGrid
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)

namespace Seeker.ParityControl105

/-- The native exchange moves the two selected raw cells and fixes every other listed and interior cell. -/
theorem runSwap (r : Room) : Executes step swapWord r (swapRoom r) := by
  have exchanged : runWire _ swapWire r.2 = swapMem r.2 := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext j; fin_cases j <;> rfl
  exact ⟨swapRoom r,⟨trivial,Prod.ext rfl exchanged.symm⟩,rfl⟩

/-- Two native exchanges restore the complete grid and mark memory. -/
theorem undoSwap (r : Room) : swapRoom (swapRoom r) = r := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i <;>
    by_cases h : i=0 <;> simp [swapRoom,swapMem,h]

/-- Advancing this aligned room once is exactly the native three-tick flight. -/
theorem nextFlight (n : ℕ) (r : Room) : move91 (room101 n r) = room101 (n+1) r := by
  simp [room101,move91,Seeker.Lineage091.lap91,Function.iterate_succ_apply']

/-- The armed forward history reaches the stated raw room on either cut. -/
theorem runLaps (b : Bool) (y : Room) : Executes step (laps b) y (atCut b y) := by
  have advance (r : Room) : Executes step lap r (swapRoom (move91 r)) :=
    (executes_append step _ _ _ _).2 ⟨_,(lapRuns91 _ _).1.2 rfl,runSwap _⟩
  have first := advance y
  change Executes step lap y (swapRoom (room101 1 y)) at first
  cases b
  · exact first
  · have second := advance (swapRoom (room101 1 y))
    change Executes step lap _ (swapRoom (swapRoom (move91 (room101 1 y)))) at second
    rw [undoSwap,nextFlight] at second
    exact (executes_append step _ _ _ _).2 ⟨_,first,second⟩

/-- The prefix of either candidate reaches its exact room before the positive read. -/
theorem beforeTest (action : Bool) (r : Room) : Executes step (prep action) r (prepared action r) := by
  cases action
  · exact runSwap r
  · rfl

/-- Matching the orientation restores all the marks before testing. -/
theorem readyRoom (b : Bool) (y : Room) : prepared b (atCut b y) = room101 (previous102 b+1) y := by
  cases b
  · exact undoSwap _
  · rfl

/-- Native positive-test execution is equivalent to choosing the reached orientation;
both raw cells may have arbitrary syntax compatible with the specified Boolean readings. -/
theorem guardIff (b a : Bool) (y : Room) (ready : armed y) :
    (∃ z, Executes step (guardWord a) (atCut b y) z) ↔ a=b := by
  let r := prepared a (atCut b y)
  have go : Executes step (prep a) (atCut b y) r := beforeTest _ _
  have active : value (r.2.1 0) = true ↔ a=b := by
    cases a <;> cases b
    · change value (y.2.1 0) = true ↔ false=false
      simp [ready.1]
    · change value (y.2.2 0) = true ↔ false=true
      simp [ready.2]
    · change value (y.2.2 0) = true ↔ true=false
      simp [ready.2]
    · change value (y.2.1 0) = true ↔ true=true
      simp [ready.1]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨q,before,_,⟨ok,_⟩,_⟩ := (executes_append step _ _ _ _).1 h
    have eq := (Seeker.Pair083.reached83 _ before).symm.trans (Seeker.Pair083.reached83 _ go)
    exact active.1 (eq ▸ ok)
  · intro eq
    exact ⟨r,(executes_append step _ _ _ _).2 ⟨r,go,r,⟨active.2 eq,rfl⟩,rfl⟩⟩

end Seeker.ParityControl105

