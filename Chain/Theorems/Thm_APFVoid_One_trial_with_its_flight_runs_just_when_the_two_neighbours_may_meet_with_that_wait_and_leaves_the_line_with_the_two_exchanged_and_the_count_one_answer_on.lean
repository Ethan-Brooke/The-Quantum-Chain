/-
name: APFVoid_One_trial_with_its_flight_runs_just_when_the_two_neighbours_may_meet_with_that_wait_and_leaves_the_line_with_the_two_exchanged_and_the_count_one_answer_on
title: One trial with its flight runs just when the two neighbours may meet with that wait, and leaves the line with the two exchanged and the count one answer on
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 exec, stepFee, book, booked, commute, newField, carry, field: one trial, its fee and what it leaves.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWordOfOneTrialWithItsFlight
import Theorems.Thm_APFVoid_The_four_places_fit_in_sixteen_of_the_inner_marks_and_a_trial_at_an_edge_the_exchange_and_the_stop_test_are_original_words_at_the_original_keys
import Definitions.Def_APFVoid_TheLineOfFourPlacesWrittenInTheInnerMarks

set_option autoImplicit false

noncomputable section

namespace Astra.ContactRun096

open APFPaper1.Continuation APFOne APFPaper6

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W kept state source)

open TwoRouteCounts096 (advance)

open RailReference096 (ending reference signal)

open JointFlight096 (Slot laps code lengthRule)

open JointReading096 (finalRoom)

open Line096 LineWire096

theorem exec (u : Try) (s z : Room) :
    Executes step (stepWord u) s z ↔ permits (tab s) u=true ∧ z=moved s u := by
  have f := (HeldPortFlight.flight (waitFor u.2) (put s u)).1
  have r := (UnitTests096.fly 4 (move91^[waitFor u.2] (put s u))).1
  constructor
  · intro h
    obtain ⟨_,a,b⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨_,c,d⟩ := (executes_append step _ _ _ _).mp a
    obtain ⟨yes,rfl⟩ := (LineWire096.next _ _ _).mp c
    rw [(Seeker.Pair083.reached83 _ d).symm.trans (Seeker.Pair083.reached83 _ f)] at b
    exact ⟨yes,(Seeker.Pair083.reached83 _ b).symm.trans (Seeker.Pair083.reached83 _ r)⟩
  · rintro ⟨h,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(LineWire096.next _ _ _).mpr ⟨h,rfl⟩,f⟩,r⟩

theorem stepFee (u : Try) : charge (stepWord u) ⊆ keys := by
  rw [stepWord,charge_append,charge_append,(HeldPortFlight.flight _ kept).2,
    (UnitTests096.fly _ kept).2,Finset.union_empty,Finset.union_empty]
  exact NativeGuard096.fee _ _

private theorem book (m n : ℕ) :
    ((advance true)^[m] (state n)).2=kept.2 := by
  induction m with
  | zero => exact (EmissionMultiplicity.flightBook _).2
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih

theorem booked (l : List Slot) : (finalRoom l).2=kept.2 := book _ _

private theorem commute : Function.Commute (advance true) move91 := by
  have atom (a b : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) (TwoWaysGrid.tickSecond b) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order a b
  have all (a : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) RouteRim096.secondLap :=
    (atom a 0).comp_right ((atom a 2).comp_right (atom a 1))
  have both : Function.Commute RouteRim096.firstLap RouteRim096.secondLap :=
    (all 0).comp_left ((all 2).comp_left (all 1))
  intro s
  exact Prod.ext (Prod.ext rfl (both s.1.2)) rfl

theorem newField (s : Slot) (l : List Slot) :
    finalRoom (s::l) = shift (laps s) (finalRoom l) := by
  let v := l.map code
  have a : reference (code s::v) = 4+reference v := by simp [reference]; omega
  have b : signal (code s::v) = signal v+laps s := by
    rw [lengthRule]; simp [signal,FamilyFlight096.elapsed]; omega
  have stepN (n k : ℕ) : state (n+k) = move91^[k] (state n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',← ih]; rfl
  change ending (code s::v)=shift (laps s) (ending v)
  rw [ending,a,b,Function.iterate_add_apply,stepN,
    (commute.iterate_left (reference v)).iterate_right (laps s) (state (signal v))]
  rfl

theorem carry (s : Room) (u : Try) : tab (moved s u)=swap (tab s) u.1 := by
  have aux (n : ℕ) (z : Room) : (move91^[n] z).2=z.2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih
  have k : (moved s u).2=(put s u).2 := aux _ _
  rw [← (moves s u).1]
  unfold tab NativeGuard096.data
  rw [k]

theorem field (s : Room) (l : List Slot) (h : s.1=(finalRoom l).1) (i : Edge) :
    (moved s (i,arm (obs (pair (tab s) i)))).1 =
      (finalRoom (obs (pair (tab s) i)::l)).1 := by
  have aux (n : ℕ) (x y : Room) (same : x.1=y.1) : (move91^[n] x).1=(move91^[n] y).1 := by
    induction n with
    | zero => exact same
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (fun v => (v.1,Seeker.Lineage091.lap91 v.2)) ih
  have extra (n : ℕ) (x y : Room) (same : x.1=y.1) :
      ((advance true)^[n] x).1=((advance true)^[n] y).1 := by
    induction n with
    | zero => exact same
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (fun v => (v.1,RouteRim096.firstLap v.2)) ih
  rw [newField,moved]
  simp only [Line096.time]
  apply extra
  apply aux
  exact h

end Astra.ContactRun096
