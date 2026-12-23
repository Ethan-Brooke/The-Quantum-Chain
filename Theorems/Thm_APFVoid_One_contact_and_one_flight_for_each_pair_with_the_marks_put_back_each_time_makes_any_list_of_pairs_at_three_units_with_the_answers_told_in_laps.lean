/-
name: APFVoid_One_contact_and_one_flight_for_each_pair_with_the_marks_put_back_each_time_makes_any_list_of_pairs_at_three_units_with_the_answers_told_in_laps
title: One contact and one flight for each pair, with the marks put back each time, makes any list of pairs at three units with the answers told in laps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. select, fee: just one of the two offers runs, and the common marks are as they were.
 2. lengthRule, delivered, whole, price, future: the list, its bill and what can follow.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheOfferForOnePairAndTheFlightOfAListOfPairs
import Theorems.Thm_APFVoid_On_096_two_members_brought_up_by_their_own_knocks_meet_at_one_contact_whose_yes_or_no_is_the_same_for_a_turn_of_either_and_turns_over_when_both_are_turned
import Definitions.Def_APFVoid_TwoMembersBroughtUpFromRestAndOneContactBetweenThem

set_option autoImplicit false

noncomputable section

namespace Astra.JointFlight096

open APFPaper1.Continuation APFOne APFPaper6 LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W kept state source)

open TwoInputs096 (Pair lamp meet joined)

open TwoRouteCounts096 (advance)

open FamilyFlight096 (Plan Row delay)

open LocalFlights096 (duration)

open RailReference096 (ending reference signal)

open RailPulse096 (ask)

open APFMark.Inside (twoModulators)

theorem select (p : Pair) (x : Bool) (s t : Room) :
    Executes step (pick p x) s t ↔ x=lamp p ∧ t=(s.1,kept.2) := by
  have h := TwoInputs096.fixed s p
  let u := joined s p
  let v := HeldPortGate.acted (RailPulse096.tap 1 false x) u
  have bit : PortGate093.flag (RailPulse096.test 1 false x) u=true ↔ x=lamp p := by
    rw [← h.2.2.2]
    cases x
    · change (!value (u.2.2 13))=true ↔ false=value (u.2.2 13)
      cases value (u.2.2 13) <;> decide
    · change value (u.2.2 13)=true ↔ true=value (u.2.2 13)
      exact eq_comm
  have test (z : Room) : Executes step (ask 1 false x) u z ↔ x=lamp p ∧ z=v := by
    constructor
    · rintro ⟨_,⟨_,rfl⟩,_,⟨hit,rfl⟩,rfl⟩; exact ⟨bit.mp hit,rfl⟩
    · rintro ⟨yes,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨bit.mpr yes,rfl⟩,rfl⟩
  have clean : Executes step HeldRoute096.clean v (s.1,kept.2) := by
    have cleanV := HeldRoute096.cleanRun v
    have eq : v.1=s.1 := h.2.2.1
    rwa [eq] at cleanV
  constructor
  · intro go
    obtain ⟨_,pre,tail⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨_,pr,seen⟩ := (executes_append step _ _ _ _).mp pre
    rw [(Seeker.Pair083.reached83 _ pr).symm.trans (Seeker.Pair083.reached83 _ h.1)] at seen
    obtain ⟨yes,rfl⟩ := (test _).mp seen
    exact ⟨yes,(Seeker.Pair083.reached83 _ tail).symm.trans (Seeker.Pair083.reached83 _ clean)⟩
  · rintro ⟨yes,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,h.1,(test v).mpr ⟨yes,rfl⟩⟩,clean⟩

theorem fee (p : Pair) (x : Bool) : charge (pick p x) ⊆ keys := by
  have test := RailPulse096.pulseCost RailLaw096.direct 1 false x
  rw [RailPulse096.pulse,charge_append,charge_append] at test
  have a := (Finset.union_subset_iff.mp (Finset.union_subset_iff.mp test).1).1
  have clean : charge HeldRoute096.clean ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  rw [pick,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset (TwoInputs096.fixed kept p).2.1 a) clean

theorem lengthRule (s : Slot) : laps s = delay duration (code s) := by
  cases s with
  | none => rfl
  | some p => simp only [laps,code]; cases lamp p <;> rfl

private theorem book (m n : ℕ) :
    ((advance true)^[m] (state n)).2=kept.2 := by
  induction m with
  | zero => exact (EmissionMultiplicity.flightBook _).2
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih

private theorem contactRun (s : Slot) (z : Room) (booked : z.2=kept.2) :
    Executes step (contact s) z z ∧ charge (contact s) ⊆ keys := by
  cases s with
  | none => exact ⟨rfl,Finset.empty_subset _⟩
  | some p => exact ⟨(select p _ z z).mpr ⟨rfl,Prod.ext rfl booked⟩,fee _ _⟩

private theorem commute : Function.Commute (advance true) move91 := by
  have atom (a b : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) (TwoWaysGrid.tickSecond b) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order a b
  have all (a : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) RouteRim096.secondLap :=
    (atom a 0).comp_right ((atom a 2).comp_right (atom a 1))
  have both : Function.Commute RouteRim096.firstLap RouteRim096.secondLap :=
    (all 0).comp_left ((all 2).comp_left (all 1))
  intro s
  exact Prod.ext (Prod.ext rfl (both s.1.2)) rfl

theorem delivered (s : Slot) (l : Plan) :
    Executes step (leg s) (ending l) (ending (code s::l)) ∧ charge (leg s) ⊆ keys := by
  have a : reference (code s::l) = 4+reference l := by simp [reference]; omega
  have b : signal (code s::l) = signal l+laps s := by
    rw [lengthRule]; simp [signal,FamilyFlight096.elapsed]; omega
  have stepN (n k : ℕ) : state (n+k) = move91^[k] (state n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',← ih]; rfl
  have h := contactRun s (ending l) (book _ _)
  have fly := HeldPortFlight.flight (laps s) (ending l)
  have back := UnitTests096.fly 4 (move91^[laps s] (ending l))
  have endEq : ending (code s::l)=(advance true)^[4] (move91^[laps s] (ending l)) := by
    rw [ending,a,b,Function.iterate_add_apply,stepN,
      (commute.iterate_left (reference l)).iterate_right (laps s) (state (signal l))]
    rfl
  rw [endEq,leg,charge_append,charge_append,fly.2,back.2,Finset.union_empty,Finset.union_empty]
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,h.1,fly.1⟩,back.1⟩,h.2⟩

theorem whole (l : List Slot) :
    Executes step (route l) source (ending (l.map code)) ∧ charge (route l)=keys := by
  induction l with
  | nil => exact RailReference096.supplied []
  | cons s ss ih =>
    have h := delivered s (ss.map code)
    rw [route,charge_append,ih.2,Finset.union_eq_left.mpr h.2]
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,h.1⟩,rfl⟩

theorem price (l : List Slot) (C : NNReal) :
    InClass C gTwo source ⟨_,route l⟩ ↔ 3≤cap C gTwo := by
  have size : (charge (route l)).card=3 := by
    rw [(whole _).2,← (TwoRouteCounts096.supplied []).2]; exact TwoRouteCounts096.prefixCost _
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [size]
  exact ⟨And.right,fun h => ⟨⟨_,(whole _).1⟩,h⟩⟩

theorem future (l : List Slot) (C : NNReal) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(route l).append w⟩ ↔
    InClass C gTwo source ⟨g,(RailReference096.withReference (l.map code)).append w⟩ := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [charge_append,charge_append,(whole _).2,(RailReference096.supplied _).2]
  apply and_congr_left
  intro _
  have cut (v : W) (ok : Executes step v source (ending (l.map code))) :
      (∃ y,Executes step (v.append w) source y) ↔ ∃ y,Executes step w (ending (l.map code)) y := by
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨_,pre,tail⟩ := (executes_append step _ _ _ _).mp h
      rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ ok)] at tail
      exact ⟨_,tail⟩
    · rintro ⟨y,h⟩; exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,ok,h⟩⟩
  rw [cut _ (whole _).1,cut _ (RailReference096.supplied _).1]

end Astra.JointFlight096
