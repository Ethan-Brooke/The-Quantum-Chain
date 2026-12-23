/-
name: APFVoid_Five_fresh_questions_of_the_field_at_six_units_in_all_each_refuse_one_total_of_the_five_and_allow_the_other_four
title: Five fresh questions of the field, at six units in all, each refuse one total of the five and allow the other four
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fly, matchField, runsTest: laps the first way, and a making.
 2. testPrice, paid: the bills.
note: P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FiveQuestionsOfTheFieldByLapsAndPlace
import Theorems.Thm_APFVoid_On_096_all_nine_preparations_reach_one_inlet_where_the_whole_field_is_that_of_none_plus_a_measured_part_for_each_bank_and_the_merge_gives_their_total_at_five_units
import Definitions.Def_APFVoid_TheWholeWordOfEachOfTheNinePreparationsAndTheFieldAtTheInlet

set_option autoImplicit false

noncomputable section

namespace Astra.UnitTests096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (zeroJ onlyAtJ JField)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W source)

open TicksBeforePair (site)

open RouteRim096 (firstLap)

open TwoRouteCounts096 (advance block legal)

open Seeker.Dispatch (Room keys)

open UnitReturn096 (fees twice final value)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected)

theorem fly (n : Nat) (s : Room) : Executes step (trip n) s ((advance true)^[n] s) ∧ charge (trip n)=∅ := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,(legal true _).1⟩,
      by rw [trip,charge_append,ih.2,(legal true s).2,Finset.empty_union]⟩

private theorem raw (n : Nat) (s : Room) : ((advance true)^[n] s).1.2=firstLap^[n] s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply']; exact congrArg firstLap ih

private theorem away (n : Nat) (j : TwoWays.Joint2) (q : V3) (diff : q≠site) :
    ∀ p, firstLap^[n] (onlyAtJ site site j) p q=zeroJ := by
  have tick {F : JField} (k : Fin 3) (h : ∀ p,F p q=zeroJ) : ∀ p,TwoWaysGrid.tickFirst k F p q=zeroJ := by
    intro p; simp [TwoWaysGrid.tickFirst,TwoWaysGrid.swapJ,MarkGrid.tickField,MarkWorld.relay,h,zeroJ]
  induction n with
  | zero => intro p; simp [onlyAtJ,diff]
  | succ n ih => rw [Function.iterate_succ_apply']; exact tick 0 (tick 2 (tick 1 ih))

private theorem cell (j k : Fin 5) :
    TwoWays.firstOpen true ((firstLap^[laps j] (onlyAtJ site site (final (value k)))) (place j) site) ↔ k≠j := by
  fin_cases j <;> fin_cases k <;> unfold TwoWays.firstOpen <;> decide +kernel

theorem matchField (j k : Fin 5) : runs (maker j) ((advance true)^[laps j] (twice k)) ↔ k≠j := by
  change (∃ q,TwoWays.firstOpen true ((((advance true)^[laps j] (twice k)).1.2) (place j) q)) ↔ _
  rw [raw,UnitReturn096.lastField]
  constructor
  · rintro ⟨q,h⟩
    by_cases e : q=site
    · subst q; exact (cell _ _).mp h
    · rw [away _ _ _ e] at h; exact (h rfl).elim
  · intro h; exact ⟨site,(cell _ _).mpr h⟩

theorem runsTest (j k : Fin 5) : (∃ y,Executes step (ask j) (twice k) y) ↔ k≠j := by
  constructor
  · rintro ⟨y,go⟩
    obtain ⟨s,pr,_,⟨accept,_⟩,_⟩ := (executes_append step _ _ _ _).mp go
    rw [(Seeker.Pair083.reached83 _ pr).symm.trans (Seeker.Pair083.reached83 _ (fly _ _).1)] at accept
    exact (matchField _ _).mp accept
  · intro h
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(fly _ _).1,_,⟨(matchField _ _).mpr h,rfl⟩,rfl⟩⟩

theorem testPrice (j k : Fin 5) : (fees k ∪ charge (ask j)).card = 6 := by
  rw [ask,charge_append,(fly _ (twice k)).2,Finset.empty_union]
  unfold fees
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  fin_cases j <;> fin_cases k <;> decide +kernel

theorem paid (a b : Seat) (j : Fin 5) (C : NNReal) :
    InClass C gTwo source ⟨_,(selected a b).append (ask j)⟩ ↔ index a b≠j ∧ 6≤ cap C gTwo := by
  rw [UnitInlet096.future,runsTest,testPrice]; rfl

end Astra.UnitTests096
