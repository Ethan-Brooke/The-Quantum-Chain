/-
name: APFVoid_Free_flights_carry_one_finished_history_to_the_reading_of_another_exactly_when_neither_edge_of_the_reference_or_of_the_signal_would_have_to_go_back
title: Free flights carry one finished history to the reading of another exactly when neither edge of the reference or of the signal would have to go back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 coordinates, compare, detectable, run, passage, possible, contains.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_HowFarTheReferenceAndTheSignalOfAHistoryReachAndAPairOfFreeFlights
import Theorems.Thm_APFVoid_More_visits_carry_one_history_to_another_exactly_when_neither_its_length_with_the_excess_nor_its_length_less_it_falls_and_a_change_with_undoing_that_keeps_it_keeps_length
import Definitions.Def_APFVoid_OneHistoryCarriedToAnotherByMoreVisitsAndAChangeOfHistoriesThatFollowsIt

set_option autoImplicit false

noncomputable section

namespace Astra.Flight047

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

open APFPaper6 APFPaper6.TurnRule3

open TwoRouteCounts096 (room advance field)

open JointFlight096 (code)

open RailReference096 (signal reference)

open Seeker.Lineage091 (move91)

theorem coordinates (p : Tape) : R p=2+4*p.length ∧ (S p:ℤ)=2+2*height p := by
  have k := (LevelTrial096.edges (Lone096.endAt p)).2.2
  rw [List.length_map] at k
  refine ⟨by simp [R,reference],?_⟩
  unfold S height val
  omega

theorem compare (p q : Tape) : onward p q ↔ R p≤R q ∧ S p≤S q := by
  have x := coordinates p
  have y := coordinates q
  unfold onward;omega

theorem detectable {a b c d : ℕ} (e : room a b=room c d) : a≤c ∧ b≤d := by
  constructor
  · by_contra! h
    obtain ⟨s,j⟩ := TwoRouteCounts096.visible true a b
    rw [e] at j
    exact TwoRouteCounts096.past true c d a h s j
  · by_contra! h
    obtain ⟨s,j⟩ := TwoRouteCounts096.visible false a b
    rw [e] at j
    exact TwoRouteCounts096.past false c d b h s j

private theorem commute : Function.Commute RouteRim096.firstLap RouteRim096.secondLap := by
  have atom (a b : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) (TwoWaysGrid.tickSecond b) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order a b
  have all (a : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) RouteRim096.secondLap :=
    (atom a 0).comp_right ((atom a 2).comp_right (atom a 1))
  exact (all 0).comp_left ((all 2).comp_left (all 1))

theorem run (a b i j : ℕ) : Executes step (flight i j) (room a b) (room (a+i) (b+j)) ∧
    charge (flight i j)=∅ := by
  have nextR (n : ℕ) : (advance true)^[n] (room a (b+j))=room (a+n) (b+j) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      change advance true (room (a+n) (b+j))=room (a+n+1) (b+j)
      simp [room,advance,field,Function.iterate_succ_apply']
  have nextS (n : ℕ) : move91^[n] (room a b)=room a (b+n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      change advance false (room a (b+n))=room a (b+n+1)
      simp only [advance,room,field,Bool.false_eq_true,if_false,Function.iterate_succ_apply']
      rw [(commute.iterate_left a) (RouteRim096.secondLap^[b+n] EmissionMultiplicity.kept.1.2)]
  have f := HeldPortFlight.flight j (room a b)
  have g := UnitTests096.fly i (room a (b+j))
  rw [nextS] at f
  rw [nextR] at g
  rw [flight,executes_append,charge_append,f.2,g.2,Finset.union_empty]
  exact ⟨⟨_,f.1,g.1⟩,rfl⟩

theorem passage (p q : Tape) (a b : ℕ) :
    Ends ((done p).append (flight a b)) (q.map cell) ↔
      R p+a=R q ∧ S p+b=S q := by
  have k := Lone096.endAt p
  have h := run (R p) (S p) a b
  rw [Ends,charge_append,k.2,h.2,Finset.union_empty,and_iff_left rfl,LapTests096.coordinates]
  have x := k.1
  rw [LapTests096.coordinates] at x
  change Executes step _ _ (room (R p) (S p)) at x
  constructor
  · intro e
    have z := (executes_append step _ _ _ _).mpr ⟨_,x,h.1⟩
    have eq : room (R p+a) (S p+b)=room (R q) (S q) :=
      (Seeker.Pair083.reached83 _ z).symm.trans (Seeker.Pair083.reached83 _ e)
    have j := detectable eq
    have l := detectable eq.symm
    omega
  · rintro ⟨u,v⟩
    rw [u,v] at h
    exact (executes_append step _ _ _ _).mpr ⟨_,x,h.1⟩

theorem possible (p q : Tape) :
    onward p q ↔ ∃ a b : ℕ, Ends ((done p).append (flight a b)) (q.map cell) := by
  rw [compare]
  constructor
  · intro e
    exact ⟨R q-R p,S q-S p,(passage _ _ _ _).mpr ⟨by omega,by omega⟩⟩
  · rintro ⟨a,b,k⟩
    rw [passage] at k;omega

theorem contains (p q : Tape) (h : can p q) : onward p q := by
  rw [cone] at h
  unfold onward height;omega

end Astra.Flight047
