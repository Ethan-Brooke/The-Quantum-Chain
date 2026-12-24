/-
name: APFVoid_Whatever_a_vacancy_advances_two_families_exchanged_on_096_give_one_signed_count_in_every_order_and_the_same_answers_at_three_epsilon_and_at_four_the_edges_tell_it
title: Whatever a vacancy advances, two families exchanged on 096 give one signed count in every order and the same answers at three epsilon, and at four the edges tell it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 count, value, readout, sameThree, sameFour, anyOrder, ends, fixed, calibration.
note: What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheEdgesOfTheReferenceAndOfTheSignalAfterAWordAndTheVacanciesInAList
import Theorems.Thm_APFVoid_With_a_vacancy_taking_any_set_number_of_neutral_advances_the_exchanges_on_096_run_in_the_same_orders_on_the_same_keys_and_with_one_advance_the_word_is_the_first_one
import Definitions.Def_APFVoid_TheExchangeWordOn096WithASetNumberOfNeutralAdvancesForAVacancy

set_option autoImplicit false

noncomputable section

namespace Astra.Width053

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open Exchange053 (word expand)

open Flight053 (post)

open LevelTrial096 (portsOf)

open Complete096 (input)

open Line096 (Pass Try)

theorem count (k : ℕ) (l : List Slot) :
    (expand k l).length+blanks l=l.length+k*blanks l := by
  induction l with
  | nil => simp [expand,blanks]
  | cons a l ih =>
    change (post k a ++ expand k l).length + _ = _
    cases a <;> simp only [post,blanks,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,Nat.mul_add,Nat.mul_one] <;> omega

theorem value (k : ℕ) (l : List Slot) : measured 2 (expand k l)=measured 2 l := by
  rw [JointReading096.decoded 2 four.ge,JointReading096.decoded 2 four.ge]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((post k a ++ expand k l).map unit).sum=_
    rw [List.map_append,List.sum_append,ih]
    cases a <;> simp [post,unit]

theorem readout {w : W} {l : List Slot} (h : Ends w l) :
    ref w=2+4*l.length ∧ (sig w:ℤ)=(ref w:ℤ)+2*measured 2 l := by
  obtain ⟨a,b,c⟩ := LevelTrial096.edges h
  unfold ref sig
  rw [a.csSup_eq,b.csSup_eq]
  push_cast
  exact ⟨rfl,c⟩

theorem sameThree {w v : W} {l r : List Slot} (h : Ends w l) (g : Ends v r) :
    point 1 w=point 1 v := by
  rw [Divide047.paid,Spent096.terminal h g 1 three.ge]
  exact .inl (by rw [three];norm_num)

theorem sameFour {w v : W} {l r : List Slot} (h : Ends w l) (g : Ends v r) :
    point 2 w=point 2 v ↔ l.length=r.length ∧ measured 2 l=measured 2 r := by
  rw [Divide047.paid,Spent096.terminal h g 2 (by rw [four];norm_num),
    JointReading096.erased 2 four.ge,four]
  simp

variable {a b : Family} {us : List Try}

theorem anyOrder (ha : a.length≤2) (hb : b.length≤2) (k : ℕ) (u : List Try) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,word k a b u⟩ ↔ (∃ e, Pass (input a b) u e) ∧ 3≤cap C gTwo := by
  rw [Banks096.price (Exchange053.spent _ _ _ _)]
  simp only [Exchange053.endpoint k a b ha hb]
  simp

theorem ends (ha : a.length≤2) (hb : b.length≤2) (p : ∃ e, Pass (input a b) us e) (k : ℕ) :
    Ends (word k a b us) (expand k (grid 2 2 a b)) :=
  ⟨(Exchange053.endpoint k a b ha hb us _).mpr ⟨p,rfl⟩,Exchange053.spent _ _ _ _⟩

theorem fixed (ha : a.length≤2) (hb : b.length≤2) (p : ∃ e, Pass (input a b) us e) (k : ℕ) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (word k a b us)
      (finalRoom (expand k (grid 2 2 a b))) ∧
    us.length=4 ∧
    ref (word k a b us)+4*blanks (grid 2 2 a b)=18+4*k*blanks (grid 2 2 a b) ∧
    (sig (word k a b us):ℤ)=(ref (word k a b us):ℤ)+2*measured 2 (grid 2 2 a b) := by
  have e := ends ha hb p k
  obtain ⟨u,l⟩ := readout e
  rw [value] at l
  obtain ⟨z,v⟩ := p
  have t := Complete096.visits a b ha hb v
  have y := t.1.length_eq
  rw [List.length_map,List.length_reverse,←(Line096.covers v).2,t.2] at y
  have r := count k (grid 2 2 a b)
  rw [y] at r
  refine ⟨ReturnPass096.registered e,t.2,?_,l⟩
  rw [u,Nat.mul_assoc]
  omega

theorem calibration (ha : a.length≤2) (hb : b.length≤2) (p : ∃ e, Pass (input a b) us e)
    (vacant : 0<blanks (grid 2 2 a b)) (k : ℕ) :
    point 1 (word k a b us)=point 1 (Once096.full a b us) ∧
    (point 2 (word k a b us)=point 2 (Once096.full a b us) ↔ k=1) := by
  rw [←Exchange053.original]
  have h := ends ha hb p k
  have g := ends ha hb p 1
  refine ⟨sameThree h g,?_,fun e => by rw [e]⟩
  intro m
  have j := ((sameFour h g).mp m).1
  have z := count k (grid 2 2 a b)
  rw [j] at z
  have e := (count 1 (grid 2 2 a b)).symm.trans z
  exact (Nat.eq_of_mul_eq_mul_right vacant (Nat.add_left_cancel e)).symm

end Astra.Width053
