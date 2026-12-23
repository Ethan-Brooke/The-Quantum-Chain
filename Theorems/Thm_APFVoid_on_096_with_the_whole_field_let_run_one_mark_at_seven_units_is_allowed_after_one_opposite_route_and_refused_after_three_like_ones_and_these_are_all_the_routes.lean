/-
name: APFVoid_on_096_with_the_whole_field_let_run_one_mark_at_seven_units_is_allowed_after_one_opposite_route_and_refused_after_three_like_ones_and_these_are_all_the_routes
title: On 096, with the whole field let run, one mark at seven units is allowed after one opposite route and refused after three like ones, and these are all the routes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, three against one, Closet void/three-against-one-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. opens, singleFee, paid: with no row set apart first, one mark at seven units in all is allowed after the one and refused after the three.
 2. whichRoutes: of all 512 headings from each place, exactly three reach the signal from the one and exactly one from the other.
 3. unitValues: each of the three brings the same amount, and the one brings the reverse.
note: So the three and the one are counted by the grid itself. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheRowsOfTheWholeFieldOn096AndTheHeadingsThatReachTheSignal
import Theorems.Thm_APFVoid_on_096_three_like_routes_and_one_opposite_arrive_in_the_ratio_minus_three_to_one_with_one_bill_and_one_later_question_tells_them_apart_unless_first_set_alone
import Theorems.Thm_APFVoid_on_096_one_opposite_pair_of_routes_is_removed_from_a_completed_reading_with_the_same_room_the_same_bill_and_the_same_paid_futures
import Definitions.Def_APFVoid_TwoHistoriesOn096OneOfThreeLikeRoutesAndOneOfOneOppositeRoute
import Definitions.Def_APFVoid_TheThreeRoutesOf096TheirFilterAndTheWordsOfTheTwoPreparations

set_option autoImplicit false

noncomputable section

namespace Astra.WholeFieldRead096

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91 flightWord91)

open Astra.EmissionMultiplicity Astra.ThreeAgainstOne096

private theorem afterFlight (s : Room) (p : V3) (lower : Bool) :
    row (move91 s) p lower = lap (row s p lower) := by cases lower <;> rfl

private theorem afterMark (s : Room) (p q : V3) (lower b : Bool) :
    row (act (make q b) s) p lower = pulse q (MarkWorld.partOn b (row s p lower q)) := by
  funext v
  have made : (act (make q b) s).1.2 = TwoWaysGrid.madeSecondF q b s.1.2 := rfl
  unfold row
  rw [made]
  cases lower <;> by_cases h : v=q <;>
    simp [TwoWaysGrid.madeSecondF,TwoWays.gainSecond,pulse,h,TwoWaysGrid.zeroJ,nil4]

private theorem afterFlightT (t : Trial) (p : V3) (b : Bool) :
    row (Flight t).room p b = lap (row t.room p b) := afterFlight _ _ _

private theorem afterMarkT (t : Trial) (p q : V3) (lower b : Bool) :
    row (Mark t q b).room p lower = pulse q (MarkWorld.partOn b (row t.room p lower q)) :=
  afterMark _ _ _ _ _

private theorem initialRow (p : V3) (lower : Bool) :
    row kept p lower = pulse site (base (decide (p=site)) lower) := by
  have loc : kept.1.2 = TwoWaysGrid.onlyAtJ site site
      (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
    change CornerScalar.field _ (TwoWaysGrid.onlyAtJ site site TwoWays.singlet) = _
    rw [CornerScalar.localized]
  funext q
  unfold row
  rw [loc]
  by_cases h : p=site <;> by_cases k : q=site <;> cases lower <;>
    simp [TwoWaysGrid.onlyAtJ,pulse,base,h,k,TwoWaysGrid.zeroJ,nil4] <;> rfl

private theorem branchRows (p : V3) (lower single : Bool) :
    row (branch single).room p lower = pulse (port single) (seedAt (base (decide (p=site)) lower) single) := by
  have f : row first.room p lower = pulse high (transfer site high true (base (decide (p=site)) lower)) := by
    change row (act (make high true) (move91 kept)) p lower = _
    rw [afterMark,afterFlight,initialRow]
    rfl
  unfold branch common toLow backHome
  simp only [afterMarkT,afterFlightT,f]
  rfl

private theorem seedValues (home lower single : Bool) :
    seedAt (base home lower) single = seedValue home lower single := by
  cases home <;> cases lower <;> cases single <;> decide +kernel

private theorem finalRow (p : V3) (lower single : Bool) :
    MarkWorld.partOn false (row (Flight (arrived single)).room p lower detector) =
      (if p=site ∧ single=true then (if lower then ⟨0,0,16,0⟩ else ⟨0,0,0,-16⟩) else nil4) := by
  unfold arrived
  rw [afterFlightT,afterFlightT,afterFlightT,afterFlightT,branchRows,seedValues]
  by_cases h : p=site <;> simp only [h,decide_true,decide_false,true_and,false_and,if_false] <;>
    cases single <;> cases lower <;> decide +kernel

private theorem oneRow {v : Num4} : MarkWorld.SideOpen false v ↔ MarkWorld.partOn false v ≠ nil4 := by
  simp [MarkWorld.SideOpen,MarkWorld.partOn,nil4]; tauto

theorem opens (single : Bool) :
    runs (make detector false) (Flight (arrived single)).room ↔ single=true := by
  constructor
  · rintro ⟨p,h⟩
    cases single with
    | true => rfl
    | false =>
      change MarkWorld.SideOpen false (row _ p false detector) ∨ MarkWorld.SideOpen false (row _ p true detector) at h
      rw [oneRow,oneRow,finalRow,finalRow] at h
      simp at h
  · rintro rfl
    refine ⟨site,Or.inl ?_⟩
    change MarkWorld.SideOpen false (row _ site false detector)
    rw [oneRow,finalRow]; decide

theorem singleFee (single : Bool) : (charge (word single)).card = 7 := by
  rw [word,charge_append]
  have flight (t : Trial) : charge (Flight t).word = charge t.word := by
    rw [Flight,charge_append,(Seeker.Lineage091.lapRuns91 t.room t.room).2,Finset.union_empty]
  rw [flight,spent]
  change (sharedKeys ∪ ({addr detector false} ∪ ∅)).card = 7
  unfold sharedKeys
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide +kernel

theorem paid (C : NNReal) (single : Bool) :
    InClass C gTwo source ⟨gTwo,word single⟩ ↔ single=true ∧ 7 ≤ cap C gTwo := by
  have path : Reached (Flight (arrived single)) :=
    (executes_append step _ _ _ _).mpr ⟨_,reached single,(Seeker.Lineage091.lapRuns91 _ _).1.mpr rfl⟩
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ _
  rw [singleFee]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,go⟩
    obtain ⟨y,pre,_,⟨guard,_⟩,_⟩ := (executes_append step _ _ _ _).mp go
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ path)
    exact (opens single).mp (eq ▸ guard)
  · intro b
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,path,_,⟨(opens single).mpr b,rfl⟩,rfl⟩⟩

-- Nine independent spatial headings. The three contributing choices
-- of y are obtained by reversing exactly one lap from the high port.

open Astra.OppositeDeletion096 (Triple placeLap straight survivor plusRoute minusRoute)

theorem whichRoutes (single : Bool) :
    ∀ x y z : Triple, endPoint (port single) x y z = signal ↔
      x=straight ∧ z=straight ∧ (if single then y=straight else y=survivor ∨ y=plusRoute ∨ y=minusRoute) := by
  unfold Triple
  simp only [Prod.forall]
  cases single <;> simp only [Bool.false_eq_true,if_false,if_true] <;> decide +kernel

theorem unitValues :
    weight false survivor = ⟨0,-4,0,0⟩ ∧ weight false plusRoute = ⟨0,-4,0,0⟩ ∧
    weight false minusRoute = ⟨0,-4,0,0⟩ ∧ weight true straight = ⟨0,4,0,0⟩ := by decide +kernel

end Astra.WholeFieldRead096
