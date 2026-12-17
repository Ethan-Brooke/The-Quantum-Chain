/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_the_native_knock_first_settles_at_four_and_tests_its_last_change
title: Each native knock first settles at four and its last changing mark can be checked twice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Row 416 and the calibrated positive tests on the reached room from pass 150.
statement: All four input and phase choices give an exact first fixed time. Both positive observations restore the whole room at their cuts, the tested knock ends at the original native endpoint and it uses only existing keys.
-/
import Definitions.Def_APFSeeker_TwoConsecutiveKnocksTestedOnTheirLastChangingMarks

set_option autoImplicit false

namespace Seeker.Time185
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open APFPaper5.K1.TheKnockForced

/-- Row 416 on the concrete reached cuts. This includes times strictly before three. -/
theorem firstHeld (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p) (t : ℕ) :
    resting k s t ↔ 4 ≤ t := by
  unfold resting
  rw [Trace150.cutReading k s p hp]
  let z : APFPaper5.K1.SideAndRing.St := (input p,eight p)
  have hz : held z := Interface149.eightHeld p
  have ok := the_knock_crosses_the_input_is_held_and_four_or_more_steps_give_its_ring z hz
  change eightStep (!z.1) (settle eightStep (!z.1) t z.2) = settle eightStep (!z.1) t z.2 ↔ _
  constructor
  · intro ht
    by_contra! lt
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show t ≤ 3 by omega)
    have eq := from_a_held_state_with_the_input_crossed_any_held_ring_the_circuit_reaches_is_the_knocks z hz t ht
    apply three_steps_are_not_enough_from_any_held_state z hz
    rw [hj,running_the_ring_k_steps_and_then_j_more_is_running_it_k_plus_j_steps,
      APFPaper5.K1.while_the_input_stays_a_settled_ring_stays _ _ _ ht j]
    exact congrArg Prod.snd eq
  · intro ht
    rw [ok.2.2 t ht]
    have fixed : eightStep (knock z).1 (knock z).2 = (knock z).2 := ok.2.1
    rw [ok.1] at fixed
    exact fixed

theorem portTable (p : Phase) :
    expected p 3 (lastPort p) = input p ∧ expected p 4 (lastPort p) = (!input p) := by
  fin_cases p <;> decide +kernel

theorem testAt (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p)
    (h : s.2.1 0 = scratch) (n : ℕ) (b : Bool) (z : Room) :
    Executes step (ask k p b) (cut k s n) z ↔
    b = expected p n (lastPort p) ∧ z = cut k s n := by
  have listed : (cut k s n).2.1 0 = scratch := (congrFun (Trace150.cutListed k s n) 0).trans h
  rw [ask,Tap150.calibratedIff _ _ _ _ _ listed, Trace150.readsAtCut k s p hp]
  exact and_congr_left' eq_comm

theorem tested (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p)
    (h : s.2.1 0 = scratch) : Tested k s p := by
  have hb : Executes step (third k) s (cut k s 3) :=
    (executes_append step (pre k) (.single (tick k)) _ _).2
      ⟨_,Split150.preRuns k s,_,⟨trivial,rfl⟩,rfl⟩
  have h3 (t : Bool) (z : Room) := testAt k s p hp h 3 t z
  have h4 (t : Bool) (z : Room) := testAt k s p hp h 4 t z
  simp only [(portTable p).1] at h3
  simp only [(portTable p).2] at h4
  have go3 := (h3 (input p) _).2 ⟨rfl,rfl⟩
  have go4 := (h4 (!input p) _).2 ⟨rfl,rfl⟩
  have endEq : cut k s 4 = after k s := Split150.endpoint k s
  refine ⟨hp,hb,go3,⟨_,⟨trivial,rfl⟩,rfl⟩,go4,h3,h4,?_,endEq,firstHeld k s p hp⟩
  rw [← endEq,leg,executes_append]
  exact ⟨_, (executes_append step _ _ _ _).2 ⟨_,hb,go3⟩, _,⟨trivial,rfl⟩,go4⟩

theorem thirdCost (k : Fin 2) : charge (third k) ⊆ keys := by
  rw [third,charge_append,Split150.preCharge,← Knock132.nativeCharge]
  have empty : charge (.single (tick k)) = ∅ := by
    change keptFrag _ _ _ (tick k) ∪ ∅ = ∅
    rw [Split150.keptTick,Finset.union_empty]
  rw [empty,Finset.union_empty]
  exact Knock132.nativeCost k

theorem legCost (k : Fin 2) (p : Phase) : charge (leg k p) ⊆ keys := by
  rw [leg,charge_append,charge_append]
  apply Finset.union_subset (Finset.union_subset (thirdCost k) (Tap150.calibratedCost _ _ _))
  change keptFrag _ _ _ (tick k) ∪ charge (ask k p (!input p)) ⊆ keys
  rw [Split150.keptTick,Finset.empty_union]
  exact Tap150.calibratedCost _ _ _

end Seeker.Time185
