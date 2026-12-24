/-
name: APFVoid_Any_number_of_neutral_flights_after_the_load_keeps_every_inner_mark_and_clearing_after_four_of_them_leaves_the_same_room_as_four_empty_places
title: Any number of neutral flights after the load keeps every inner mark, and clearing after four of them leaves the same room as four empty places
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 neutral, spatial, retain, holds, price, lateClean: with no member looked at.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLoadFollowedByNeutralFlights
import Theorems.Thm_APFVoid_After_the_loading_run_both_listed_marks_read_marked_and_the_usual_clearing_pays_for_just_those_two_so_clearing_after_the_run_adds_nothing_to_its_three_units
import Definitions.Def_APFVoid_TheTwoListedMarksReadMarkedAndTheTwoAddressesOfTheList

set_option autoImplicit false

noncomputable section

namespace Astra.Intact096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open TwoRouteCounts096 (advance)

open EmissionMultiplicity (W source kept)

open Once096 (live launch)

open JointReading096 (Family finalRoom grid)

open JointFlight096 (Slot leg)

open LineWire096 (tab)

open ContactRun096 (shift)

/-- One neutral flight in the actual spatial field. No marks action at all. -/
theorem neutral (s : Room) :
    Executes step (leg none) s (shift 4 s) ∧ charge (leg none)=∅ ∧
      (shift 4 s).2=s.2 := by
  have f := HeldPortFlight.flight 4 s
  have b := UnitTests096.fly 4 (move91^[4] s)
  have first : Executes step (JointFlight096.contact none) s s := rfl
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,first,f.1⟩,b.1⟩,?_,rfl⟩
  rw [leg,charge_append,charge_append]
  change (∅ ∪ charge (EmissionMultiplicity.run 4)) ∪ charge (UnitTests096.trip 4)=∅
  rw [f.2,b.2,Finset.empty_union,Finset.empty_union]

theorem spatial (s t : Room) (h : s.1=t.1) : (shift 4 s).1=(shift 4 t).1 := by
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
  exact extra 4 _ _ (aux 4 _ _ h)

theorem retain (a b : Family) (n : ℕ) :
    Executes step (path a b n) source (point a b n) ∧ charge (path a b n)=keys ∧
    (point a b n).1=(finalRoom (List.replicate n none)).1 ∧
    (point a b n).2=(live a b).2 := by
  induction n with
  | zero =>
    have k := Once096.once a b
    exact ⟨k.1,k.2.1,k.2.2.1,rfl⟩
  | succ n ih =>
    have k := neutral (point a b n)
    have e : path a b (n+1)=(path a b n).append (leg none) := rfl
    have u : point a b (n+1)=shift 4 (point a b n) := rfl
    rw [e,u,charge_append,k.2.1,ih.2.1,Finset.union_empty]
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,k.1⟩,rfl,?_,k.2.2.trans ih.2.2.2⟩
    rw [List.replicate_succ,ContactRun096.newField]
    exact spatial _ _ ih.2.2.1

theorem holds (a b : Family) (n : ℕ) :
    tab (point a b n)=Complete096.input a b ∧
    Written096.markedHere (point a b n) ∧
    Line096.stop (tab (point a b n))=false := by
  have e := (retain a b n).2.2.2
  have m : Written096.markedHere (point a b n) := by
    unfold Written096.markedHere; rw [e]; exact Written096.drawn a b
  have k : tab (point a b n)=Complete096.input a b := by
    unfold tab NativeGuard096.data
    rw [e]
    exact (Once096.once a b).2.2.2
  exact ⟨k,m,by rw [k]; rfl⟩

theorem price (a b : Family) (n : ℕ) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,path a b n⟩ ↔ 3≤cap C gTwo :=
  (Banks096.price (retain a b n).2.1 C).trans (and_iff_right ⟨_,(retain a b n).1⟩)

theorem lateClean (a b : Family) :
    SameStop096.Ends ((path a b 4).append HeldRoute096.clean) (grid 2 2 [] []) := by
  have k := retain a b 4
  have e : ((point a b 4).1,kept.2) = finalRoom (grid 2 2 [] []) :=
    Prod.ext k.2.2.1 (ContactRun096.booked _).symm
  have h := HeldRoute096.cleanRun (point a b 4)
  rw [e] at h
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,k.1,h⟩,
    by rw [charge_append,k.2.1,Finset.union_eq_left.mpr Banks096.cleanFee]⟩

end Astra.Intact096
