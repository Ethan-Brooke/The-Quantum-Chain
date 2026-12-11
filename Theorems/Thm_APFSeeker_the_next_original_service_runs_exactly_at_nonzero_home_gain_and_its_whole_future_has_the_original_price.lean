/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_next_original_service_runs_exactly_at_nonzero_home_gain_and_its_whole_future_has_the_original_price
title: The exact original service succeeds at a nonzero home gain and then has the original paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3 and 115, original APFOne task and service.
status: Original supplied world, two instrumented flight depths, original three-key histories.
statement: At every delay the actual home gain specifies the availability of the complete original service. Once that service runs, every paid continuation has the answer given at the first successful finish.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_three_reached_histories_have_exact_depth_profiles_and_the_two_middle_finishes_coincide_in_every_future_test
import Theorems.Thm_APFSeeker_spatial_reflection_identifies_the_two_home_diagonals_of_every_original_flight_power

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

open Seeker.Orbit101 (lapRun101 lapCharge101 roomAdd101 writerRun101)
open Seeker.FlightSymbol (homeDiagonal gain)
open APFPaper6.TwoWaysGrid (gainPair zeroJ onlyAtJ)
open APFOne.LoadedInlet (fly)

/-- The actual reference execution, including the two flights of the original
word, its writer, and its complete keeper. No assumption of a live writer. -/
theorem referenceRun (C : NNReal) (hr : Respects C) {x y : Room}
    (hy : y ∈ served92 C hr x) (n k : ℕ) (live : gain (n+k+2) ≠ (0,0)) :
    Executes step (reuse k) (room101 n y) (ServingMotion.finish (state (gain (n+k+2)) y)) := by
  have before : Executes step Seeker.Coupling.motion (room101 (n+k) y) (room101 (n+k+2) y) := by
    rw [← roomAdd101 (n+k) 2 y]
    exact (Seeker.Lineage091.sixRuns91 _ _).1.2 rfl
  have capture := writerRun101 C hr x y hy _ _ live (homeDiagonal _)
  obtain ⟨_,_,_,run,_⟩ := hy
  obtain ⟨_,_,paid,_⟩ := Seeker.Home100.servedShape run
  have capStep : step gTwo gTwo (writer site) (room101 (n+k+2) y)
      (state (gain (n+k+2)) y) := by
    obtain ⟨u,stepAt,eq⟩ := capture
    exact (show u = state (gain (n+k+2)) y from eq) ▸ stepAt
  refine (executes_append step _ _ _ _).2 ⟨_,lapRun101 k _,?_⟩
  rw [roomAdd101]
  refine (executes_append step Seeker.Coupling.motion (writeServe site) _ _).2
    ⟨_,before,_,capStep,?_⟩
  exact (ServingMotion.executes_iff site _ _).2 ⟨paid,rfl⟩

theorem referenceLive {x y z : Room} (run : Executes step sameWord.val.2 x y) (n k : ℕ)
    (go : Executes step (reuse k) (room101 n y) z) : gain (n+k+2) ≠ (0,0) := by
  obtain ⟨u,delay,service⟩ := (executes_append step _ _ _ _).1 go
  have eq := (Seeker.Pair083.reached83 _ delay).symm.trans
    (Seeker.Pair083.reached83 _ (lapRun101 k (room101 n y)))
  subst u
  rw [roomAdd101] at service
  obtain ⟨v,motion,_,⟨openHome,_⟩,_⟩ :=
    (executes_append step Seeker.Coupling.motion (writeServe site) _ _).1 service
  have eqv : v = room101 (n+k+2) y := by
    rw [← roomAdd101 (n+k) 2 y]
    exact (Seeker.Lineage091.sixRuns91 _ _).1.1 motion
  subst v
  obtain ⟨j,loc,_,_⟩ := Seeker.Home100.servedShape run
  change gainPair false (((fly^[n+k+2]) y.1.2) site site) ≠ zeroJ at openHome
  rw [loc,homeDiagonal] at openHome
  intro dead
  rw [dead] at openHome
  apply openHome
  simp [CornerScalar.joint,CornerScalar.num,APFPaper6.TwoWays.cmul,zeroJ]

theorem reusePrice (k : ℕ) : charge (reuse k) = keys := by
  change charge ((laps101 k).append Seeker.Coupling.trial) = keys
  rw [charge_append,lapCharge101,Finset.empty_union,Seeker.Coupling.cost.2.1]

theorem totalPrice (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) (r : Route) (k : ℕ) :
    charge (prefixWord b r) = keys ∧ charge (complete b r k) = keys ∧
    ∀ ε, bill86 ε (complete b r k) = 3*ε := by
  obtain ⟨_,_,_,paid,_⟩ := routeFacts C hc hr run b r
  have h : charge (complete b r k) = keys := by
    rw [complete,charge_append,paid,reusePrice,Finset.union_idempotent]
  exact ⟨paid,h,priced97 _ h⟩

/-- A second complete service contains all three keys. Hence including the
actual spent prefix leaves its admission answer unchanged at the matched depth. -/
theorem transport (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) (r : Route) (k : ℕ)
    {t : APFOne.Ctx} (u : Word Fr gTwo t) :
    InClass C gTwo x ⟨t,(complete b r k).append u⟩ ↔
    InClass C gTwo (room101 (depth b r) y) ⟨t,(reuse k).append u⟩ := by
  rw [complete,Word.append_assoc]
  refine (routeFuture C hc hr run b r ⟨t,(reuse k).append u⟩).trans (and_iff_left_of_imp ?_)
  intro ok
  change calibration gTwo (keys ∪ charge ((reuse k).append u)) ≤ cap C gTwo
  have small : calibration gTwo (charge ((reuse k).append u)) ≤ cap C gTwo := ok.2
  rw [charge_append,reusePrice,← Finset.union_assoc,Finset.union_idempotent]
  rwa [charge_append,reusePrice] at small

theorem whenService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (r : Route) (k : ℕ) :
    InClass C gTwo x ⟨gTwo,complete b r k⟩ ↔ gain (depth b r+k+2) ≠ (0,0) := by
  have eq := transport C hc hr run b r k (.nil gTwo)
  rw [Word.append_nil,Word.append_nil] at eq
  rw [eq]
  constructor
  · rintro ⟨⟨z,go⟩,_⟩
    exact referenceLive run _ _ go
  · intro h
    have hy : y ∈ served92 C hr x := ⟨x,rfl,ad,run,met⟩
    refine ⟨⟨_,referenceRun C hr hy _ _ h⟩,?_⟩
    change calibration gTwo (charge (reuse k)) ≤ cap C gTwo
    rw [reusePrice]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Reuse116
