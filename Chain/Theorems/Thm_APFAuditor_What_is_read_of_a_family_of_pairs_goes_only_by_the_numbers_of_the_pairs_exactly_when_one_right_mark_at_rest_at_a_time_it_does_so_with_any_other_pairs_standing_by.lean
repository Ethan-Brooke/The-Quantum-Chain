/-
name: APFAuditor_What_is_read_of_a_family_of_pairs_goes_only_by_the_numbers_of_the_pairs_exactly_when_one_right_mark_at_rest_at_a_time_it_does_so_with_any_other_pairs_standing_by
title: What is read of a family of pairs goes only by the numbers of the pairs exactly when, one right mark at rest at a time, it does so with any other pairs standing by
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. columnNumber, columns: a family of pairs is the sum of its columns.
 2. iffContext, enough: the exact test, and what it gives for sums of pairs of families.
 3. backgroundMatters: without the other pairs standing by it is not enough.
note: The background is any fixed one, and the test is asked for every one. That such comparisons are in scope of an actual reading is not shown. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReadingOfOneLeftFamilyAgainstOneMarkAtRestWithOtherPairsStandingBy
import Theorems.Thm_APFSib_If_the_adding_sentence_reaches_what_two_hold_together_whatever_is_read_of_it_goes_by_the_pairs_of_their_two_numbers_and_nothing_more_and_a_turn_of_either_is_one_turn
import Definitions.Def_APFSib_WhatTwoHoldTogetherAsAFamilyOfPairsAndReadingOnlyThroughMultiplicity

set_option autoImplicit false

namespace APFAuditor.Background303

open APFSib.Nowhere APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether
  APFSib.TheCalculussRing

variable {A B X : Type} [DecidableEq A] [DecidableEq B]

theorem columnNumber (l : B) (P : Family (A × B)) (k : A) :
    number (column l P) k = number P (k,l) := by
  induction P using Multiset.induction_on with
  | empty => simp [column,number_zero]
  | cons m s ih =>
    obtain ⟨⟨i,j⟩,q⟩ := m
    unfold column at *
    rw [Multiset.map_cons,Multiset.sum_cons,number_add,Pi.add_apply,ih,number_cons]
    by_cases e : j = l
    · simp [e,number_one]
    · simp [e,number_zero]

omit [DecidableEq A] in
theorem columns [Fintype B] (P : Family (A × B)) :
    (∑ l, together (column l P) {(l,rest)}) = P := by
  induction P using Multiset.induction_on with
  | empty => simp [column,APFSib.Nowhere.none]
  | cons m s ih =>
    obtain ⟨⟨i,j⟩,q⟩ := m
    have back : on q rest = q := (by decide : ∀ x, on x rest = x) q
    have step : ∀ l : B,
        together (column l (((i,j),q) ::ₘ s)) {(l,rest)} =
        (if j = l then ({((i,j),q)} : Family (A × B)) else 0)
         + together (column l s) {(l,rest)} := by
      intro l
      unfold column
      rw [Multiset.map_cons,Multiset.sum_cons,beside]
      by_cases e : j = l
      · simp [e,one_with,back]
      · simp [e,APFSib.Nowhere.none]
    simp_rw [step]
    rw [Finset.sum_add_distrib,ih]
    simp

/-- Equivalence for any result type. The background must stay in the
comparison, and the test is required for every such background. -/
theorem iffContext [Fintype B] (R : Family (A × B) → X) :
    OnlyThrough R ↔ InContext R := by
  constructor
  · intro h D l s t e
    apply h
    rw [number_add,number_add]
    congr 1
    funext p
    rw [APFSib.Nowhere.its_number,APFSib.Nowhere.its_number,e]
  · intro h P Q e
    have change : ∀ (S : Finset B) (D : Family (A × B)),
        R (D + ∑ l ∈ S, together (column l P) {(l,rest)}) =
        R (D + ∑ l ∈ S, together (column l Q) {(l,rest)}) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro D; rfl
      | insert l S ne ih =>
        intro D
        have eq : number (column l P) = number (column l Q) := by
          funext k
          rw [columnNumber,columnNumber,e]
        rw [Finset.sum_insert ne,Finset.sum_insert ne,← add_assoc,← add_assoc,ih]
        rw [add_right_comm D,add_right_comm D (together (column l Q) _)]
        exact h _ l _ _ eq
    simpa only [columns,zero_add] using change Finset.univ 0

theorem enough [Fintype B] (R : Family (A × B) → X) (h : InContext R)
    (P Q : List (Family A × Family B))
    (e : ∀ k l, (P.map fun p => number p.1 k * number p.2 l).sum =
      (Q.map fun p => number p.1 k * number p.2 l).sum) :
    R (P.map fun p => together p.1 p.2).sum = R (Q.map fun p => together p.1 p.2).sum :=
  (P10_of_a_family_of_pairs R ((iffContext R).2 h)).1 P Q e

theorem backgroundMatters : ∃ R : Family (Bool × Bool) → Prop,
    (∀ t, OnlyThrough fun s => R (together s t)) ∧
    (∀ s, OnlyThrough fun t => R (together s t)) ∧ ¬ InContext R := by
  obtain ⟨R,a,b,c⟩ := each_alone_is_not_enough_for_sums
  exact ⟨R,a,b,fun h => c ((iffContext R).2 h)⟩

end APFAuditor.Background303
