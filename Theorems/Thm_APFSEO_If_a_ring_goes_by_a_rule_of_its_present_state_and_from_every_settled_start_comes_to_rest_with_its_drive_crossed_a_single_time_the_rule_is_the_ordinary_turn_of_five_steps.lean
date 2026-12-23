/-
name: APFSEO_If_a_ring_goes_by_a_rule_of_its_present_state_and_from_every_settled_start_comes_to_rest_with_its_drive_crossed_a_single_time_the_rule_is_the_ordinary_turn_of_five_steps
title: If a ring goes by a rule of its present state and from every settled start comes to rest with its drive crossed a single time, the rule is the ordinary turn of five steps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fixed_tail, begins, first_four: every step is forced.
 2. clean_is_rotation, rotation_clean, exact_motion: exactly then.
note: That the drive is crossed a single time is a premise, and so is that the ring moves of itself. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleOfThePresentStateAndAReturnWithOneCrossingOfTheDrive
import Theorems.Thm_APFSEO_After_a_paid_service_the_self_timed_wire_gives_one_common_turn_at_every_fifth_use_on_both_original_launches_and_beside_it_the_way_back_is_allowed_at_the_same_whole_bill
import Definitions.Def_APFSEO_OneWireRepeated

set_option autoImplicit false

namespace RawOrbit

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

theorem fixed_tail (f : St → St) (a : St) {i n : ℕ} (le : i ≤ n)
    (e : f (f^[i] a) = f^[i] a) : f^[n] a = f^[i] a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,Function.iterate_add_apply]
  clear le
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,e]

theorem begins {f : St → St} (move : ∀ z, allowed z (f z)) {a : St} (ha : held a)
    {n : ℕ} (d : (f^[n] a).1 ≠ a.1) : f a = flip a := by
  rcases move a with e|⟨l,u⟩
  · exact e
  · have stop : f a = a := Prod.ext l (quiet ha u)
    exact (d (congrArg Prod.fst (fixed_tail f a (Nat.zero_le n) stop))).elim

theorem first_four {f : St → St} (move : ∀ z, allowed z (f z)) {a : St} (ha : held a)
    {n : ℕ} (r : held (f^[n] a)) (d : (f^[n] a).1 ≠ a.1)
    (m : ∀ i j : ℕ, i ≤ j → j ≤ n → (f^[i] a).1 ≠ a.1 → (f^[j] a).1 ≠ a.1)
    (k : ℕ) (h : k ≤ 4) : k+1 ≤ n ∧ f^[k+1] a = pulse k a := by
  induction k with
  | zero =>
    have nz : n ≠ 0 := by rintro rfl; exact d rfl
    exact ⟨by omega, begins move ha d⟩
  | succ k ih =>
    obtain ⟨le,e⟩ := ih (by omega)
    have unsettled : ¬ held (f^[k+1] a) := by rw [e]; exact before_rest _ ha _ h
    have lt : k + 1 < n := lt_of_le_of_ne le (by intro t; rw [t] at unsettled; contradiction)
    have moving : f (f^[k+1] a) ≠ f^[k+1] a := by
      intro fixed
      rw [fixed_tail f a le fixed] at r
      contradiction
    have newD : (f^[k+1] a).1 ≠ a.1 := by
      rw [e]; change (!a.1) ≠ a.1; cases a.1 <;> decide
    have nextD := m (k+1) (k+2) (by omega) lt newD
    rw [Function.iterate_succ_apply' f (k+1),e] at nextD
    rw [Function.iterate_succ_apply' f (k+1),e]
    rw [e] at moving
    refine ⟨lt,?_⟩
    rcases move (pulse k a) with back|⟨same,update⟩
    · rw [back] at nextD
      exact (nextD (show (!(!a.1)) = a.1 by simp)).elim
    · obtain ⟨i,soleGate⟩ := one_enabled a ha k h
      exact Prod.ext same (forced_update soleGate update (fun eq => moving (Prod.ext same eq)))

theorem clean_is_rotation {f : St → St} (move : ∀ z, allowed z (f z))
    (run : clean f) : standard f := by
  intro a ha n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    obtain ⟨t,r,d,m⟩ := run a ha
    have short (i : ℕ) (h : i ≤ 4) : f^[i+1] a = tick^[i+1] a :=
      (first_four move ha r d m i h).2.trans (steps a ha i h).symm
    by_cases h : n ≤ 5
    · cases n with
      | zero => rfl
      | succ i => exact short i (by omega)
    · rw [show n = n-5 + 5 by omega,Function.iterate_add_apply,Function.iterate_add_apply,
          short 4 (by decide), (first_return a ha).1]
      exact ih _ (by omega) _ (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter a ha).1

theorem rotation_clean {f : St → St} (run : standard f) : clean f := by
  intro a ha
  have d (i : ℕ) (l : 0 < i) (h : i ≤ 5) : (f^[i] a).1 ≠ a.1 := by
    cases i with
    | zero => omega
    | succ i =>
      rw [run _ ha,steps _ ha _ (by omega)]
      change (!a.1) ≠ a.1
      cases a.1 <;> decide
  refine ⟨5,?_,d 5 (by decide) le_rfl,?_⟩
  · rw [run _ ha,(first_return a ha).1]
    exact (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter a ha).1
  · intro i j l h e
    have nz : i ≠ 0 := by rintro rfl; exact e rfl
    exact d j (by omega) h

theorem exact_motion {f : St → St} (move : ∀ z, allowed z (f z)) :
    clean f ↔ standard f := ⟨clean_is_rotation move,rotation_clean⟩

end RawOrbit
