/-
name: APFVoid_For_any_two_families_with_places_set_aside_the_paid_answers_at_the_end_give_the_sum_over_all_pairs_and_the_finished_rooms_are_the_same_exactly_when_that_sum_is
title: For any two families with places set aside, the paid answers at the end give the sum over all pairs, and the finished rooms are the same exactly when that sum is
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. transfer, last, paid, decoded: the answer is read off the allowed questions alone, at four units each.
 2. erased, allTests, width, pairs, raw: one room for one answer, at fixed places.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhatIsReadAtTheEndAndTheGridOfPairsOfTwoFamilies
import Theorems.Thm_APFVoid_One_contact_and_one_flight_for_each_pair_with_the_marks_put_back_each_time_makes_any_list_of_pairs_at_three_units_with_the_answers_told_in_laps
import Definitions.Def_APFVoid_TheOfferForOnePairAndTheFlightOfAListOfPairs

set_option autoImplicit false

noncomputable section

namespace Astra.JointReading096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (source)

open OccupiedFlight (charge)

open JointFlight096 (Slot route code)

open TwoInputs096 (Phase answer lamp)

open RailReading096 (Profile read)

open RailReference096 (ending reference signal)

open FamilyRule096 (total)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem transfer (C : NNReal) (l : List Slot) :
    observations C l = RailReading096.answers C (l.map code) := by
  funext way
  ext n
  simp only [observations,RailReading096.answers,Set.mem_ofPred_eq]
  exact exists_congr fun s => JointFlight096.future _ _ _

theorem last (C : NNReal) (ok : 4≤cap C gTwo) (l : List Slot) (way : Bool) :
    IsGreatest (observations C l way)
      (if way then reference (l.map code) else signal (l.map code)) := by
  rw [transfer]; exact RailReading096.last C ok _ _

theorem paid (l : List Slot) (C : NNReal) (way : Bool) (p : APFPaper6.TurnRule3.V3) (s : Bool) :
    InClass C gTwo source ⟨gTwo,(route l).append (.single (probe way p s))⟩ ↔
      runs (probe way p s) (finalRoom l) ∧ 4≤cap C gTwo := by
  rw [JointFlight096.future,RailReference096.paidProbe]; rfl

theorem decoded (C : NNReal) (ok : 4≤cap C gTwo) (l : List Slot) :
    measured C l=(l.map unit).sum := by
  rw [measured,transfer,(RailReading096.decoded C ok _).1]
  have each (s : Slot) : UnitSeats096.val (code s).1 + UnitSeats096.val (code s).2 = unit s := by
    cases s with
    | none => rfl
    | some p => simp only [unit,code,answer]; cases lamp p <;> rfl
  simp [total,List.map_map,Function.comp_def,each]

theorem erased (C : NNReal) (ok : 4≤cap C gTwo) (l r : List Slot) :
    finalRoom l = finalRoom r ↔ l.length=r.length ∧ measured C l=measured C r := by
  constructor
  · intro h
    have agree : observations C l=observations C r := by
      funext way
      ext n
      simp only [observations,Set.mem_ofPred_eq]
      apply exists_congr
      intro s
      rw [paid,paid,h]
    have widths (x : List Slot) : RailReading096.rows (observations C x) = x.length := by
      rw [transfer,(RailReading096.decoded C ok _).2,List.length_map]
    exact ⟨(widths l).symm.trans ((congrArg RailReading096.rows agree).trans (widths r)),congrArg read agree⟩
  · rintro ⟨width,eq⟩
    have w : reference (l.map code)=reference (r.map code) := by simp [reference,width]
    have a := RailReference096.readout (l.map code)
    have b := RailReference096.readout (r.map code)
    rw [measured,measured,transfer,transfer,(RailReading096.decoded C ok _).1,
      (RailReading096.decoded C ok _).1] at eq
    have t : signal (l.map code)=signal (r.map code) := by omega
    rw [finalRoom,finalRoom,ending,ending,w,t]

theorem allTests (C : NNReal) (ok : 4≤cap C gTwo) (l r : List Slot) :
    (∀ {g : Ctx} (w : Word Fr gTwo g),InClass C gTwo source ⟨g,(route l).append w⟩ ↔
        InClass C gTwo source ⟨g,(route r).append w⟩) ↔ finalRoom l=finalRoom r := by
  have agrees : (∀ {g : Ctx} (w : Word Fr gTwo g), InClass C gTwo source ⟨g,(route l).append w⟩ ↔
        InClass C gTwo source ⟨g,(route r).append w⟩) ↔ RailReference096.same C (l.map code) (r.map code) := by
    constructor
    · intro h g w; rw [←JointFlight096.future,←JointFlight096.future]; exact h w
    · intro h g w; rw [JointFlight096.future,JointFlight096.future]; exact h w
  rw [agrees,RailReference096.classified C ok,erased C ok,measured,measured,transfer,transfer,
    (RailReading096.decoded C ok _).1,(RailReading096.decoded C ok _).1,List.length_map,List.length_map]

private theorem paddedSum (n : ℕ) (l : Family) (u : Option Phase → ℤ) (zero : u none=0) :
    ((pad n l).map u).sum=(l.map fun x => u (some x)).sum := by
  simp [pad,List.map_map,Function.comp_def,zero]

theorem width (n m : ℕ) (a b : Family) (ha : a.length≤n) (hb : b.length≤m) :
    (grid n m a b).length=n*m := by
  have plen (i : ℕ) (l : Family) (h : l.length ≤ i) : (pad i l).length=i := by
    simp [pad]; omega
  have area (l : List (Option Phase)) :
      (l.flatMap fun x => (pad m b).map (encounter x)).length=l.length*m := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih,plen m b hb,Nat.add_mul,Nat.add_comm]
  rw [grid,area,plen n a ha]

theorem pairs (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ) (a b : Family) :
    J C n m a b = score a b := by
  rw [J,decoded C ok,grid]
  have inner (x : Option Phase) : (((pad m b).map (encounter x)).map unit).sum =
      (b.map fun y => unit (encounter x (some y))).sum := by
    rw [List.map_map]
    exact paddedSum m b (unit ∘ encounter x) (by cases x <;> rfl)
  let u := fun x : Option Phase => (b.map fun y => unit (encounter x (some y))).sum
  have reduce (l : List (Option Phase)) :
      ((l.flatMap fun x => (pad m b).map (encounter x)).map unit).sum=(l.map u).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,inner,ih]; rfl
  rw [reduce,paddedSum n a u]
  · rfl
  · have van (y : Phase) : unit (encounter none (some y))=0 := rfl
    simp [u,van]

theorem raw (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ) (a b c d : Family)
    (ha : a.length≤n) (hb : b.length≤m) (hc : c.length≤n) (hd : d.length≤m) :
    finalRoom (grid n m a b) = finalRoom (grid n m c d) ↔ J C n m a b = J C n m c d := by
  rw [erased C ok,width _ _ _ _ ha hb,width _ _ _ _ hc hd,and_iff_right rfl]; rfl

end Astra.JointReading096
