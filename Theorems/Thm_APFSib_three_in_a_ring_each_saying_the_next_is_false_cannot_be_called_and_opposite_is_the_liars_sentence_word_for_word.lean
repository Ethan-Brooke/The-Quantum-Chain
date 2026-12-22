/-
name: APFSib_three_in_a_ring_each_saying_the_next_is_false_cannot_be_called_and_opposite_is_the_liars_sentence_word_for_word
title: Three in a ring, each saying the next is false, cannot be called, and "opposite" is the liar's sentence word for word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Three in a ring, each saying the next is false: no calling true or false will do. Two will do.
 2. Any two of the three sentences can stand together.
 3. Two occupants are opposite exactly when the liar's sentence holds of the ways they turn the joint.
 4. So three occupants of one joint are not opposite in every pair.
note: The author, 16:17: "we have to use this". Three occupants on one joint is a premise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatOneSaysOfAnotherAndATurnTakenWithTheJointOrAgainstIt
import Theorems.Thm_APFSib_one_pair_leans_neither_way_and_one_choice_for_every_pair_with_three_members_on_one_joint_is_the_same_way_round
import Definitions.Def_APFSib_TheProductPartAndTheMirrorPartOfABlockAndATurnOfThePlane

set_option autoImplicit false

namespace APFSib.ThreeLiars

/-- **1.** Three in a ring, each saying the next is false: no calling of them true or false will do. -/
theorem three_liars_cannot_be_called : ¬ ∃ a b c : Bool, Says a b ∧ Says b c ∧ Says c a := by decide

/-- **2.** Two will do: one is true and the other false. -/
theorem two_liars_can : ∀ a b : Bool, (Says a b ∧ Says b a) ↔ a ≠ b := by decide

/-- **3.** Any two of the three sentences can stand together. Only all three cannot. -/
theorem any_two_sentences_can_stand :
    (∃ a b c : Bool, Says a b ∧ Says b c) ∧ (∃ a b c : Bool, Says b c ∧ Says c a) ∧
      ∃ a b c : Bool, Says a b ∧ Says c a := by decide

section Occupants

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **4.** Two occupants are opposite exactly when the liar's sentence holds of the ways they turn the joint. -/
theorem opposite_is_the_liars_sentence (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x) (x : V) (hx : x ≠ 0)
    (a b : Bool) : (∀ y, turnBy J a y = -turnBy J b y) ↔ Says a b := by
  have no : ¬ ∀ y, J y = -J y := fun h => by
    have z : ∀ y, J y = 0 := fun y => by
      have w : (2 : ℝ) • J y = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (h y)
      exact (smul_eq_zero.mp w).resolve_left two_ne_zero
    exact hx (neg_eq_zero.mp ((hJ x).symm.trans (z (J x))))
  have no' : ¬ ∀ y, -J y = J y := fun h => no fun y => (h y).symm
  cases a <;> cases b <;> simp [turnBy, Says, no, no']

/-- **5.** So three occupants of one joint are not opposite in every pair. -/
theorem three_occupants_are_not_all_opposite (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x) (x : V) (hx : x ≠ 0)
    (a b c : Bool) : ¬ ((∀ y, turnBy J a y = -turnBy J b y) ∧ (∀ y, turnBy J b y = -turnBy J c y) ∧
      ∀ y, turnBy J c y = -turnBy J a y) := by
  rw [opposite_is_the_liars_sentence J hJ x hx, opposite_is_the_liars_sentence J hJ x hx,
    opposite_is_the_liars_sentence J hJ x hx]
  exact fun h => three_liars_cannot_be_called ⟨a, b, c, h⟩

end Occupants

end APFSib.ThreeLiars
