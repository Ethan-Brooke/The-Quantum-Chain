/-
name: APFAuditor_if_the_seconds_knock_adds_a_fixed_step_seen_after_two_and_equal_answers_stay_equal_when_changed_over_the_answer_is_the_sum_or_the_difference
title: If the second's knock adds a fixed step, seen after two, and equal answers stay equal when changed over, the answer is the sum or the difference
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 242, 21 December 2026, Closet auditor/242, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On a four-phase answer.
 1. row, live, bridge, transfer: then the first's knock adds a fixed step as well.
 2. oneStep: that equal answers stay equal when changed over holds exactly for the sum and the difference, but for a start.
 3. noGuard: with both steps given, they are equal or opposite, seen or not.
 4. actualRule: what the changing over does is then nothing, or a reflection about the start.
 5. guardMatters: without "seen after two" there is another.
note: So one step and the change-over leave exactly the fork. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AFourPhaseAnswerWithAFixedSecondStepAndEqualAnswersChangedOver
import Theorems.Thm_APFBuilder_read_on_the_unordered_pairs_a_covariant_reading_of_two_counts_is_the_total_with_the_mirror_it_is_the_difference_and_there_is_no_third
import Definitions.Def_APFBuilder_TheUnorderedPairsOfTwoCountsOfQuarterTurnsTheirTotalAndOneLap

set_option autoImplicit false

namespace Auditor.Fold242

open Builder.Fold571

theorem row (f : Q → Q → Q) (q : Q) (hq : steps f q) (a b : Q) :
    f a b = f a 0 + b*q := by
  have r : ∀ n : ℕ, f a (n : Q) = f a 0 + (n : Q)*q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hq, ih]; ring
  simpa using r b.val

theorem live (f : Q → Q → Q) (q : Q) (hq : steps f q) (h : f 0 2 ≠ f 0 0) :
    2*q ≠ 0 := by
  intro e
  apply h
  rw [row f q hq 0 2, e, add_zero]

/-- A single bridge between the axes suffices for exchange to transport the second step. -/
theorem transfer (f : Q → Q → Q) (q : Q) (hq : steps f q) (d : descends f)
    (x : Q) (hx : f x 0 = f 0 1) :
    ∀ a b, f (a+1) b = f a b + x*q := by
  intro a b
  have k : f x a = f 0 (a+1) := by
    rw [row f q hq x a, hx, row f q hq 0 1, row f q hq 0 (a+1)]
    ring
  have t := d x a 0 (a+1) k
  rw [row f q hq (a+1) b, ← t, row f q hq a x, row f q hq a b]
  ring

theorem bridge (f : Q → Q → Q) (q : Q) (hq : steps f q) (d : descends f)
    (h : f 0 2 ≠ f 0 0) : ∃ x, f x 0 = f 0 1 := by
  have surj : ∀ q : Q, 2*q ≠ 0 → ∀ c y : Q, ∃ x : Q, c+x*q = y := by decide
  obtain ⟨x,hx⟩ := surj q (live f q hq h) (f 0 0) (f 1 0)
  exact ⟨x,d 0 x 1 0 ((row f q hq 0 x).trans hx)⟩

/-- Exact criterion under one live step. -/
theorem oneStep (f : Q → Q → Q) (q : Q) (hq : steps f q) (h : f 0 2 ≠ f 0 0) :
    descends f ↔
      (∀ a b, f a b = f 0 0 + (a+b)*q) ∨
      (∀ a b, f a b = f 0 0 + (b-a)*q) := by
  constructor
  · intro d
    obtain ⟨x,hx⟩ := bridge f q hq d h
    have hp := transfer f q hq d x hx
    have hf := covariant_form f (x*q) q hp hq
    have hw : ∀ a b u v : Q, a*(x*q)+b*q = u*(x*q)+v*q →
        b*(x*q)+a*q = v*(x*q)+u*q := by
      intro a b u v e
      have k : f a b = f u v := by rw [hf a b, hf u v, add_assoc, add_assoc, e]
      have t := d a b u v k
      rw [hf b a, hf v u, add_assoc, add_assoc] at t
      exact add_left_cancel t
    rcases steps_agree_up_to_sign (x*q) q (live f q hq h) hw with e | e
    · left; intro a b; rw [hf, e]; ring
    · right; intro a b; rw [hf, e]; ring
  · rintro (ht | hd) a b x y e
    · rw [ht a b, ht x y] at e
      rw [ht b a, ht y x, add_comm b a, add_comm y x, e]
    · have k (u v : Q) : f v u = 2*f 0 0 - f u v := by rw [hd v u, hd u v]; ring
      rw [k, k x y, e]

/-- With both advances given the sign dichotomy does not need visibility. -/
theorem noGuard (f : Q → Q → Q) (p q : Q)
    (hp : ∀ a b, f (a+1) b = f a b + p) (hq : steps f q) (d : descends f) :
    p = q ∨ p = -q := by
  have t := covariant_form f p q hp hq
  have k : ∀ p q : Q, (∀ a : Q, a*p = 0 ↔ a*q = 0) → p = q ∨ p = -q := by decide
  apply k
  intro a
  have s : f a 0 = f 0 0 ↔ f 0 a = f 0 0 :=
    ⟨d a 0 0 0, d 0 a 0 0⟩
  rw [t a 0, t 0 a] at s
  simpa using s

/-- Offset matters when the exchange reflects. -/
theorem actualRule (f : Q → Q → Q) (q : Q) (hq : steps f q) (h : f 0 2 ≠ f 0 0)
    (g : Q → Q) (hg : ∀ a b, f b a = g (f a b)) :
    (∀ y, g y = y) ∨ (∀ y, g y = 2*f 0 0 - y) := by
  have d : descends f := by intro a b x y e; rw [hg a b, hg x y,e]
  have surj : ∀ q : Q, 2*q ≠ 0 → ∀ c y : Q, ∃ x : Q, c+x*q = y := by decide
  have all (y : Q) : ∃ x, f 0 x = y := by
    obtain ⟨x,e⟩ := surj q (live f q hq h) (f 0 0) y
    exact ⟨x,(row f q hq 0 x).trans e⟩
  rcases (oneStep f q hq h).mp d with a|b
  · left; intro y; obtain ⟨x,rfl⟩ := all y
    rw [← hg, a x 0, a 0 x, add_comm x 0]
  · right; intro y; obtain ⟨x,rfl⟩ := all y
    rw [← hg, b x 0, b 0 x]; ring

theorem guardMatters : steps bits 2 ∧ descends bits ∧
    bits 0 2 = bits 0 0 ∧ ¬ ∃ p, ∀ a b, bits (a+1) b = bits a b + p := by
  unfold steps descends
  decide

end Auditor.Fold242
