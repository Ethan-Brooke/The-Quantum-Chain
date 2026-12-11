/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_earlier_gate_fixes_the_next_service_clock_but_one_more_flight_gives_the_same_answer_as_the_return
title: The same next-service clock works for recovery and for an additional outward flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3 and 115, original APFOne task and service.
status: Original supplied world, two instrumented flight depths, original three-key histories.
statement: The original read or writer enabled at the first encounter predicts which of two service times succeeds. Continuing outward also has that timing but has a different full profile before service. Every suffix after successful reuse has the same whole-history admission answer.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_successful_reuse_after_any_wait_has_the_original_whole_budget_future_and_the_full_carried_task
import Theorems.Thm_APFSeeker_the_native_home_reading_of_the_original_grid_at_the_five_next_service_times

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

open Seeker.Offer115
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (laps101)

namespace Seeker.Reuse116

open Seeker.FlightSymbol (gain)

/-- The three alternatives face the identical test at the identical delay.
The clock label false means immediate reuse, true means one extra flight. -/
theorem timeTable (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (r : Route) (later : Bool) :
    InClass C gTwo x ⟨gTwo,complete b r (previous102 later)⟩ ↔
      if r = .keep then later ≠ b else later = b := by
  rw [whenService C hc hr run ad met]
  obtain ⟨two,three,four,five,six⟩ := smallGains
  cases b <;> cases r <;> cases later <;>
    norm_num [depth,previous102,two,three,four,five,six] <;> decide

/-- The signpost is a positive native guard earlier in this very history.
No installation of a device that remembers or enforces this timing is assumed. -/
theorem gateTest (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b a : Bool) :
    (InClass C gTwo x ⟨gTwo,complete b .recover (previous102 a)⟩ ↔ runs (gate a) (first b y)) ∧
    (InClass C gTwo x ⟨gTwo,complete b .keep (previous102 a)⟩ ↔ ¬ runs (gate a) (first b y)) ∧
    (InClass C gTwo x ⟨gTwo,complete b .onward (previous102 a)⟩ ↔ runs (gate a) (first b y)) := by
  simp only [timeTable C hc hr run ad met,firstOnly run b a]
  cases a <;> cases b <;> decide

/-- The full profiles refer to the rooms *before* reusing the original word.
No claim that a separating probe fits after the paid prefix is needed here. -/
theorem distinctBefore (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) :
    InClass C gTwo (finish b .recover y) ≠ InClass C gTwo (finish b .onward y) := by
  obtain ⟨_,_,_,_,_,recov⟩ := routeFacts C hc hr run b .recover
  obtain ⟨_,_,_,_,_,out⟩ := routeFacts C hc hr run b .onward
  have hy : y ∈ served92 C hr x := ⟨x,rfl,ad,run,met⟩
  intro h
  have eq := Seeker.Radius102.profileDepth102 C hc hr x y x y hy hy
    (depth b .recover) (depth b .onward) .first (recov.symm.trans (h.trans out))
  cases b <;> contradiction

/-- The criterion for any fixed number of additional flights. Where both
services succeed, no further paid suffix can separate their histories. -/
theorem anyDelay (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (k : ℕ) :
    (InClass C gTwo x ⟨gTwo,complete b .recover k⟩ ∧
      ¬ InClass C gTwo x ⟨gTwo,complete b .onward k⟩ ↔
      gain (previous102 b+k+2) ≠ (0,0) ∧ gain (previous102 b+k+4) = (0,0)) ∧
    (InClass C gTwo x ⟨gTwo,complete b .recover k⟩ →
      InClass C gTwo x ⟨gTwo,complete b .onward k⟩ →
      remaining C x (complete b .recover k) = remaining C x (complete b .onward k)) := by
  constructor
  · rw [whenService C hc hr run ad met,whenService C hc hr run ad met,not_not]
    rw [show depth b .onward + k + 2 = previous102 b + k + 4 from by simp [depth]; omega]
    rfl
  · intro p q
    exact (afterService C hc hr run ad met b .recover k p).trans
      (afterService C hc hr run ad met b .onward k q).symm

/-- Both complete histories really execute with the original task at the
specified time. The decision to use that time remains a separate issue. -/
theorem named116 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    let k := previous102 b
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (complete b r k) = keys ∧ (∀ ε, bill86 ε (complete b r k) = 3*ε)) ∧
    ¬ InClass C gTwo x ⟨gTwo,complete b .keep k⟩ ∧
    InClass C gTwo (finish b .recover y) ≠ InClass C gTwo (finish b .onward y) ∧
    ∀ r, r ≠ Route.keep →
      InClass C gTwo x ⟨gTwo,complete b r k⟩ ∧
      remaining C x (complete b r k) = remaining C x Seeker.Coupling.trial ∧
      ∃ z, Executes step (complete b r k) x z ∧
        Executes step sameWord.val.2 (room101 k (finish b r y)) z ∧ satisfies C hr z ∧
        ∀ {t : APFOne.Ctx} (u : Word Fr gTwo t),
          InClass C gTwo x ⟨t,(complete b r k).append u⟩ ↔
            (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x y k
  obtain ⟨_,present,_,member,_,_,_,ad,exec,_,met⟩ := Seeker.Pair083.occupied83 C hc hr side m
  have run : Executes step sameWord.val.2 x y := exec
  have table := timeTable C hc hr run ad met b
  refine ⟨present,member,ad,run,met,?_,?_,distinctBefore C hc hr run ad met b,?_⟩
  · intro r
    obtain ⟨_,ok,task,_⟩ := routeFacts C hc hr run b r
    exact ⟨ok,task,(totalPrice C hc hr run b r k).2⟩
  · exact fun p => (show b ≠ b from by simpa using (table .keep b).1 p) rfl
  · intro r h
    have ok := (table r b).2 (by simp [h])
    obtain ⟨_,_,_,_,_,post,_,_,z,whole,again,full,rest⟩ := actualReuse C hc hr run ad met b r k ok
    exact ⟨ok,post,z,whole,again,full,rest⟩

end Seeker.Reuse116
