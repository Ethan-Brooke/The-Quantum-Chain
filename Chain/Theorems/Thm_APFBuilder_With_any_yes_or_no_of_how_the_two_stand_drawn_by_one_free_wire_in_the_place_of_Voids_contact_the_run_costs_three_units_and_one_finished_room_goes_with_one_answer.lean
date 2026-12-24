/-
name: APFBuilder_With_any_yes_or_no_of_how_the_two_stand_drawn_by_one_free_wire_in_the_place_of_Voids_contact_the_run_costs_three_units_and_one_finished_room_goes_with_one_answer
title: With any yes or no of how the two stand drawn by one free wire in the place of Voids contact, the run costs three units and one finished room goes with one answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, any contact in the place of Void 039s (Closet builder/650), 23 December 2026, 14:43. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. drawn, fixed: the wire draws any such yes or no in one cell.
 2. select, fee, lengthRule, delivered, whole, price, future: the flight, by Void's steps.
 3. transfer, last, paid, decoded, erased, allTests, pairs, raw: the reading and the room.
note: So the price, the reading and the room do not choose the contact. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AContactThatDrawsAnyYesOrNoOfTwoStandsAndTheRunWithIt
import Theorems.Thm_APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone
import Theorems.Thm_APFSeeker_the_sign_code_tests_precisely_the_balanced_product

set_option autoImplicit false

noncomputable section

namespace APFBuilder.AnyContact650

open APFPaper1.Continuation APFOne APFPaper6 LawsOfForm

open Astra

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open Seeker.Keep233 (bitAt selectE literal)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W kept state source)

open HeldPortGate (acted applyWire)

open TwoInputs096 (Phase Pair prep ready twoHeld)

open TwoRouteCounts096 (advance probe)

open FamilyFlight096 (Plan Row delay)

open LocalFlights096 (duration)

open RailReference096 (ending reference signal)

open RailReading096 (Profile read)

open RouteRim096 (diagonal)

open RailPulse096 (ask)

open FamilyRule096 (total)

open JointFlight096 (Slot)

open JointReading096 (Family pad encounter grid width)

open APFMark.Inside (Wire twoModulators)

theorem drawn (f : Pair → Bool) (s : Room) (p : Pair) : bitAt (ready s p) (form f) = f p := by
  let t := ready s p
  have gate (i : Fin 2) (x : Phase) (h : Seeker.Prepare150.atPhase i t x) (j : Fin 8) :
      value (t.2.2 (Seeker.Timed150.j i j)) = eight x j :=
    (Seeker.Timed150.rawGate _ _ _).trans (congrFun (congrArg Prod.snd h) j)
  have a : bitAt t (.var 6) = eight p.1 3 := gate 0 p.1 (twoHeld s p).2.2.2.1 3
  have b : bitAt t (.var 10) = eight p.1 7 := gate 0 p.1 (twoHeld s p).2.2.2.1 7
  have c : bitAt t (.var 15) = eight p.2 3 := gate 1 p.2 (twoHeld s p).2.2.2.2 3
  have d : bitAt t (.var 19) = eight p.2 7 := gate 1 p.2 (twoHeld s p).2.2.2.2 7
  have li (b : Bool) : bitAt t (literal b) = b := by cases b <;> rfl
  have st : ∀ x : Phase, stand (eight x 3) (eight x 7) = x := by decide
  change bitAt t (form f) = _
  simp only [form,Seeker.Keep233.mux,a,b,c,d,li]
  have e : f p = f (stand (eight p.1 3) (eight p.1 7),stand (eight p.2 3) (eight p.2 7)) := by rw [st,st]
  rw [e]
  cases eight p.1 3 <;> cases eight p.1 7 <;> cases eight p.2 3 <;> cases eight p.2 7 <;> rfl

theorem fixed (f : Pair → Bool) (s : Room) (p : Pair) :
    Executes step (meet f p) s (joined f s p) ∧ charge (meet f p) ⊆ keys ∧
    (joined f s p).1=s.1 ∧ value ((joined f s p).2.2 13) = f p := by
  have h := twoHeld s p
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,_,⟨trivial,rfl⟩,rfl⟩,?_,h.2.2.1,drawn f s p⟩
  rw [meet,charge_append]
  refine Finset.union_subset h.2.1 ?_
  change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators (link f))) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _

variable (f : Pair → Bool)

theorem select (p : Pair) (x : Bool) (s t : Room) :
    Executes step (pick f p x) s t ↔ x=f p ∧ t=(s.1,kept.2) := by
  have h := fixed f s p
  let u := joined f s p
  let v := HeldPortGate.acted (RailPulse096.tap 1 false x) u
  have bit : PortGate093.flag (RailPulse096.test 1 false x) u=true ↔ x=f p := by
    rw [← h.2.2.2]
    cases x
    · change (!value (u.2.2 13))=true ↔ false=value (u.2.2 13)
      cases value (u.2.2 13) <;> decide
    · change value (u.2.2 13)=true ↔ true=value (u.2.2 13)
      exact eq_comm
  have test (z : Room) : Executes step (ask 1 false x) u z ↔ x=f p ∧ z=v := by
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

theorem fee (p : Pair) (x : Bool) : charge (pick f p x) ⊆ keys := by
  have test := RailPulse096.pulseCost RailLaw096.direct 1 false x
  rw [RailPulse096.pulse,charge_append,charge_append] at test
  have a := (Finset.union_subset_iff.mp (Finset.union_subset_iff.mp test).1).1
  have clean : charge HeldRoute096.clean ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  rw [pick,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset (fixed f kept p).2.1 a) clean

theorem lengthRule (s : Slot) : laps f s = delay duration (code f s) := by
  cases s with
  | none => rfl
  | some p => simp only [laps,code]; cases f p <;> rfl

private theorem book (m n : ℕ) :
    ((advance true)^[m] (state n)).2=kept.2 := by
  induction m with
  | zero => exact (EmissionMultiplicity.flightBook _).2
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih

private theorem contactRun (s : Slot) (z : Room) (booked : z.2=kept.2) :
    Executes step (contact f s) z z ∧ charge (contact f s) ⊆ keys := by
  cases s with
  | none => exact ⟨rfl,Finset.empty_subset _⟩
  | some p => exact ⟨(select f p _ z z).mpr ⟨rfl,Prod.ext rfl booked⟩,fee f _ _⟩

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
    Executes step (leg f s) (ending l) (ending (code f s::l)) ∧ charge (leg f s) ⊆ keys := by
  have a : reference (code f s::l) = 4+reference l := by simp [reference]; omega
  have b : signal (code f s::l) = signal l+laps f s := by
    rw [lengthRule f]; simp [signal,FamilyFlight096.elapsed]; omega
  have stepN (n k : ℕ) : state (n+k) = move91^[k] (state n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',← ih]; rfl
  have h := contactRun f s (ending l) (book _ _)
  have fly := HeldPortFlight.flight (laps f s) (ending l)
  have back := UnitTests096.fly 4 (move91^[laps f s] (ending l))
  have endEq : ending (code f s::l)=(advance true)^[4] (move91^[laps f s] (ending l)) := by
    rw [ending,a,b,Function.iterate_add_apply,stepN,
      (commute.iterate_left (reference l)).iterate_right (laps f s) (state (signal l))]
    rfl
  rw [endEq,leg,charge_append,charge_append,fly.2,back.2,Finset.union_empty,Finset.union_empty]
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,h.1,fly.1⟩,back.1⟩,h.2⟩

theorem whole (l : List Slot) :
    Executes step (route f l) source (ending (l.map (code f))) ∧ charge (route f l)=keys := by
  induction l with
  | nil => exact RailReference096.supplied []
  | cons s ss ih =>
    have h := delivered f s (ss.map (code f))
    rw [route,charge_append,ih.2,Finset.union_eq_left.mpr h.2]
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,h.1⟩,rfl⟩

theorem price (l : List Slot) (C : NNReal) :
    InClass C gTwo source ⟨_,route f l⟩ ↔ 3≤cap C gTwo := by
  have size : (charge (route f l)).card=3 := by
    rw [(whole f _).2,← (TwoRouteCounts096.supplied []).2]; exact TwoRouteCounts096.prefixCost _
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [size]
  exact ⟨And.right,fun h => ⟨⟨_,(whole f _).1⟩,h⟩⟩

theorem future (l : List Slot) (C : NNReal) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(route f l).append w⟩ ↔
    InClass C gTwo source ⟨g,(RailReference096.withReference (l.map (code f))).append w⟩ := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [charge_append,charge_append,(whole f _).2,(RailReference096.supplied _).2]
  apply and_congr_left
  intro _
  have cut (v : W) (ok : Executes step v source (ending (l.map (code f)))) :
      (∃ y,Executes step (v.append w) source y) ↔ ∃ y,Executes step w (ending (l.map (code f))) y := by
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨_,pre,tail⟩ := (executes_append step _ _ _ _).mp h
      rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ ok)] at tail
      exact ⟨_,tail⟩
    · rintro ⟨y,h⟩; exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,ok,h⟩⟩
  rw [cut _ (whole f _).1,cut _ (RailReference096.supplied _).1]

theorem transfer (C : NNReal) (l : List Slot) :
    observations f C l = RailReading096.answers C (l.map (code f)) := by
  funext way
  ext n
  simp only [observations,RailReading096.answers,Set.mem_ofPred_eq]
  exact exists_congr fun s => future f _ _ _

theorem last (C : NNReal) (ok : 4≤cap C gTwo) (l : List Slot) (way : Bool) :
    IsGreatest (observations f C l way)
      (if way then reference (l.map (code f)) else signal (l.map (code f))) := by
  rw [transfer]; exact RailReading096.last C ok _ _

theorem paid (l : List Slot) (C : NNReal) (way : Bool) (p : APFPaper6.TurnRule3.V3) (s : Bool) :
    InClass C gTwo source ⟨gTwo,(route f l).append (.single (probe way p s))⟩ ↔
      runs (probe way p s) (finalRoom f l) ∧ 4≤cap C gTwo := by
  rw [future f,RailReference096.paidProbe]; rfl

theorem decoded (C : NNReal) (ok : 4≤cap C gTwo) (l : List Slot) :
    measured f C l=(l.map (unit f)).sum := by
  rw [measured,transfer,(RailReading096.decoded C ok _).1]
  have each (s : Slot) : UnitSeats096.val (code f s).1 + UnitSeats096.val (code f s).2 = unit f s := by
    cases s with
    | none => rfl
    | some p => simp only [unit,code,answer]; cases f p <;> rfl
  simp [total,List.map_map,Function.comp_def,each]

theorem erased (C : NNReal) (ok : 4≤cap C gTwo) (l r : List Slot) :
    finalRoom f l = finalRoom f r ↔ l.length=r.length ∧ measured f C l=measured f C r := by
  constructor
  · intro h
    have agree : observations f C l=observations f C r := by
      funext way
      ext n
      simp only [observations,Set.mem_ofPred_eq]
      apply exists_congr
      intro s
      rw [paid,paid,h]
    have widths (x : List Slot) : RailReading096.rows (observations f C x) = x.length := by
      rw [transfer,(RailReading096.decoded C ok _).2,List.length_map]
    exact ⟨(widths l).symm.trans ((congrArg RailReading096.rows agree).trans (widths r)),congrArg read agree⟩
  · rintro ⟨width,eq⟩
    have w : reference (l.map (code f))=reference (r.map (code f)) := by simp [reference,width]
    have a := RailReference096.readout (l.map (code f))
    have b := RailReference096.readout (r.map (code f))
    rw [measured,measured,transfer,transfer,(RailReading096.decoded C ok _).1,
      (RailReading096.decoded C ok _).1] at eq
    have t : signal (l.map (code f))=signal (r.map (code f)) := by omega
    rw [finalRoom,finalRoom,ending,ending,w,t]

theorem allTests (C : NNReal) (ok : 4≤cap C gTwo) (l r : List Slot) :
    (∀ {g : Ctx} (w : Word Fr gTwo g),InClass C gTwo source ⟨g,(route f l).append w⟩ ↔
        InClass C gTwo source ⟨g,(route f r).append w⟩) ↔ finalRoom f l=finalRoom f r := by
  have agrees : (∀ {g : Ctx} (w : Word Fr gTwo g), InClass C gTwo source ⟨g,(route f l).append w⟩ ↔
        InClass C gTwo source ⟨g,(route f r).append w⟩) ↔ RailReference096.same C (l.map (code f)) (r.map (code f)) := by
    constructor
    · intro h g w; rw [←future f,←future f]; exact h w
    · intro h g w; rw [future f,future f]; exact h w
  rw [agrees,RailReference096.classified C ok,erased f C ok,measured,measured,transfer,transfer,
    (RailReading096.decoded C ok _).1,(RailReading096.decoded C ok _).1,List.length_map,List.length_map]

private theorem paddedSum (n : ℕ) (l : Family) (u : Option Phase → ℤ) (zero : u none=0) :
    ((pad n l).map u).sum=(l.map fun x => u (some x)).sum := by
  simp [pad,List.map_map,Function.comp_def,zero]

theorem pairs (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ) (a b : Family) :
    J f C n m a b = score f a b := by
  rw [J,decoded f C ok,grid]
  have inner (x : Option Phase) : (((pad m b).map (encounter x)).map (unit f)).sum =
      (b.map fun y => unit f (encounter x (some y))).sum := by
    rw [List.map_map]
    exact paddedSum m b (unit f ∘ encounter x) (by cases x <;> rfl)
  let u := fun x : Option Phase => (b.map fun y => unit f (encounter x (some y))).sum
  have reduce (l : List (Option Phase)) :
      ((l.flatMap fun x => (pad m b).map (encounter x)).map (unit f)).sum=(l.map u).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,inner,ih]; rfl
  rw [reduce,paddedSum n a u]
  · rfl
  · have van (y : Phase) : unit f (encounter none (some y))=0 := rfl
    simp [u,van]

theorem raw (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ) (a b c d : Family)
    (ha : a.length≤n) (hb : b.length≤m) (hc : c.length≤n) (hd : d.length≤m) :
    finalRoom f (grid n m a b) = finalRoom f (grid n m c d) ↔ J f C n m a b = J f C n m c d := by
  rw [erased f C ok,width _ _ _ _ ha hb,width _ _ _ _ hc hd,and_iff_right rfl]; rfl

end APFBuilder.AnyContact650
