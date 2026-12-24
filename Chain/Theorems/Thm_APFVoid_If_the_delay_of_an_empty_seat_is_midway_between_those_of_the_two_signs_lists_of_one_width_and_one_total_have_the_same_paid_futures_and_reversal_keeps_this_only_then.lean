/-
name: APFVoid_If_the_delay_of_an_empty_seat_is_midway_between_those_of_the_two_signs_lists_of_one_width_and_one_total_have_the_same_paid_futures_and_reversal_keeps_this_only_then
title: If the delay of an empty seat is midway between those of the two signs, lists of one width and one total have the same paid futures, and reversal keeps this only then
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. turns, linear, full, counted, standard: the laps are the width and the total.
 2. hidden, oneTest, criterion, pairTest: one comparison of two lists settles whether the delay is midway, for two signs of different delay and at four units of capacity.
 3. cancellation: an opposite pair may be put for two empty seats anywhere in a list.
note: That reversal should keep agreement is a premise where it is used. It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSignedTotalOfAListAndItsReversal
import Theorems.Thm_APFVoid_On_096_any_list_of_settings_loaded_one_row_after_another_on_one_flight_is_prepared_for_three_units_and_two_lists_have_the_same_paid_futures_exactly_when_their_laps_agree
import Definitions.Def_APFVoid_RowsOfTwoSettingsLoadedOnOneFlight

set_option autoImplicit false

noncomputable section

namespace Astra.FamilyRule096

open APFPaper1.Continuation APFOne

open FamilyFlight096

open UnitSeats096 (Seat val)

open LocalFlights096 (duration)

theorem turns (l : Plan) : total (turned l) = -total l := by
  have v (a : Seat) : val (flip a) = -val a := by fin_cases a <;> decide
  induction l with
  | nil => simp [total,turned]
  | cons p ps ih =>
    simp only [turned,List.map_cons,total,List.sum_cons,opposite,v] at ih ⊢
    rw [ih]; ring

theorem linear (f : Clock) (h : balanced f) (l : Plan) :
    (elapsed f l:ℤ) = 2*(f 1:ℤ)*l.length + spacing f * total l := by
  have single (a : Seat) : (f a:ℤ) = f 1 + spacing f * val a := by
    unfold balanced at h
    fin_cases a <;> simp [val,spacing]
    omega
  induction l with
  | nil => simp [elapsed,total]
  | cons p ps ih =>
    have e : elapsed f (p::ps)=f p.1+f p.2+elapsed f ps := rfl
    rw [e,Nat.cast_add,Nat.cast_add,ih,single p.1,single p.2]
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem full (C : NNReal) (f : Clock) (h : balanced f) (l r : Plan)
    (width : l.length=r.length) (eq : total l=total r) : agrees C f l r := by
  apply coincide
  have valEq : (elapsed f l:ℤ)=elapsed f r := by rw [linear f h,linear f h,width,eq]
  exact_mod_cast valEq

theorem counted (C : NNReal) (ok : 4 ≤ cap C gTwo) (f : Clock)
    (h : balanced f) (distinct : f 0≠f 2) (l r : Plan) (width : l.length=r.length) :
    agrees C f l r ↔ total l=total r := by
  refine ⟨?_,full C f h l r width⟩
  intro eq
  have same := congrArg (fun n : ℕ => (n:ℤ)) ((classified C ok f l r).mp eq)
  change (elapsed f l:ℤ) = elapsed f r at same
  rw [linear f h,linear f h,width] at same
  have nz : spacing f ≠ 0 := by unfold spacing; unfold balanced at h; omega
  exact mul_left_cancel₀ nz (add_left_cancel same)

theorem hidden (C : NNReal) (f : Clock) :
    (left f).length=(right f).length ∧ agrees C f (left f) (right f) := by
  constructor
  · simp [left,right,pack]
  · apply coincide
    simp [left,right,pack,elapsed,delay]
    ring

theorem oneTest (C : NNReal) (ok : 4 ≤ cap C gTwo) (f : Clock) (distinct : f 0≠f 2) :
    agrees C f (turned (left f)) (turned (right f)) ↔ balanced f := by
  rw [classified C ok]
  have e : elapsed f (turned (left f)) = f 0*(f 1+f 1)+f 1*(f 0+f 1)+f 2*(f 2+f 1) := by
    simp [elapsed,turned,left,opposite,pack,delay,show flip 0=2 from rfl,
      show flip 1=1 from rfl,show flip 2=0 from rfl,Nat.add_assoc]
  have d : elapsed f (turned (right f)) = f 0*(f 0+f 1)+f 1*(f 2+f 1)+f 2*(f 1+f 1) := by
    simp [elapsed,turned,right,opposite,pack,delay,show flip 0=2 from rfl,
      show flip 1=1 from rfl,show flip 2=0 from rfl,Nat.add_assoc]
  rw [e,d]
  unfold balanced
  constructor
  · intro tie
    have factor : ((f 2:ℤ)-f 0)*((f 2:ℤ)+f 0-2*f 1)=0 := by
      have tie' := congrArg (fun n : ℕ => (n:ℤ)) tie
      dsimp at tie'
      linear_combination tie'
    rcases mul_eq_zero.mp factor with a|a <;> omega
  · intro mid
    nlinarith [congrArg (fun n : ℕ => n * f 0) mid,congrArg (fun n : ℕ => n * f 2) mid]

theorem criterion (C : NNReal) (ok : 4 ≤ cap C gTwo) (f : Clock) (distinct : f 0≠f 2) :
    stable C f ↔ balanced f := by
  constructor
  · intro s
    exact (oneTest C ok f distinct).mp (s _ _ (hidden C f).1 (hidden C f).2)
  · intro h l r w eq
    apply full C f h
    · simpa [turned] using w
    · rw [turns,turns,(counted C ok f h distinct l r w).mp eq]

theorem pairTest (C : NNReal) (ok : 4 ≤ cap C gTwo) (f : Clock) :
    agrees C f [(0,2)] [(1,1)] ↔ balanced f := by
  rw [classified C ok]
  simp [elapsed,delay,balanced,two_mul]

theorem standard (C : NNReal) (ok : 4 ≤ cap C gTwo) (l r : Plan) (width : l.length=r.length) :
    agrees C duration l r ↔ total l=total r :=
  counted C ok duration (by decide +kernel) (by decide +kernel) l r width

theorem cancellation (C : NNReal) (a b : Plan) (s : Seat) :
    agrees C duration (a++[(s,flip s)]++b) (a++[(1,1)]++b) := by
  apply full C duration (by decide +kernel)
  · simp
  · have v : val s + val (flip s)=val 1+val 1 := by fin_cases s <;> decide
    simp only [total,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,v]

end Astra.FamilyRule096
