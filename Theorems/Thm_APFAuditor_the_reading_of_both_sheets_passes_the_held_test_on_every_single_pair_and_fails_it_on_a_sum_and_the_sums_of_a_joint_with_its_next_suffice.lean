/-
name: APFAuditor_the_reading_of_both_sheets_passes_the_held_test_on_every_single_pair_and_fails_it_on_a_sum_and_the_sums_of_a_joint_with_its_next_suffice
title: The reading of both sheets passes the held test on every single pair and fails it on a sum, and the sums of a joint with its next suffice
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 297A, on Sib's page of 21:26, Closet 5a449a9d2, auditor/297A/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No
 statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. additive, change, visible, eachPair: the product with the mirror adds; on every single pair where it reads something, some yes or no of it re-enters when both step, if the records allow the run.
 2. sumFails: on a pair beside itself after both have stepped it stands still and reads something, and a turn of the one and a turn of the other differ.
 3. aligned, alignedFixed: a reading that adds and reads nought of every joint beside its own next has one shared turn; each such sum is as it was after both step.
note: So the held test has to be asked of sums, and it is enough to ask it of these. That it holds of them is not given. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_what_the_fold_leaves_out_of_a_raw_joint_is_what_is_as_it_was_after_both_step_and_if_what_two_hold_re_enters_then_a_turn_of_either_is_the_same
import Definitions.Def_APFSib_BothOfTwoStepRawJointsSideBySideAndAReadingThatReEntersWhenBothStep

set_option autoImplicit false

namespace APFAuditor.Still297

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants

open APFSib.Basement APFSib.WhatStandsStill

theorem additive : Adds bothSheets := by
  intro R S
  apply Prod.ext
  · apply Zsqrtd.ext <;> simp [bothSheets,fold,add4,add1] <;> ring
  · apply Prod.ext <;> simp [bothSheets,mirror,add4,add1] <;> ring

theorem change (R : Raw4) : (bothSheets (both R)).1 = -(bothSheets R).1 := by
  apply Zsqrtd.ext <;> simp [bothSheets,both,knockFirst,knockSecond,knockA,knockB,fold]

theorem visible (a b : Num4) (n : bothSheets (raw4 a b) ≠ 0) :
    (bothSheets (raw4 a b)).1 ≠ 0 := by
  have mult (z w : GaussianInt) : fold (rawOf z w) = z * w := by
    apply Zsqrtd.ext <;> simp [fold,rawOf] <;> ring
  intro e
  change fold (rawOf (top a) (top b)) = 0 at e
  rw [mult, mul_eq_zero] at e
  apply n
  rcases e with h | h <;> simp [bothSheets,raw4,fold,rawOf,mirror,h] <;> rfl

/-- On any permitted single pair, a changing distinction witnesses the test.
The other sheet can still retain a fixed reading. -/
theorem eachPair {Rec : Type*} (allows : Rec → Raw4 → Prop) (K : Finset Rec)
    (a b : Num4) (n : bothSheets (raw4 a b) ≠ 0)
    (run : HeldOn allows K both (raw4 a b)) :
    ∃ d : GaussianInt × (ℤ × ℤ) → Bool,
      HeldOnD (fun d S => d (bothSheets S)) allows K both d (raw4 a b) := by
  classical
  let v := (bothSheets (raw4 a b)).1
  have ne : -v ≠ v := by
    intro h
    apply visible a b n
    have hr := congrArg Zsqrtd.re h
    have hi := congrArg Zsqrtd.im h
    change v = 0
    simp at hr hi
    apply Zsqrtd.ext <;> simp <;> omega
  refine ⟨fun w => decide (w.1 = v),run,?_⟩
  have cases' (t : ℕ) : (bothSheets (both^[t] (raw4 a b))).1 = v ∨
      (bothSheets (both^[t] (raw4 a b))).1 = -v := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',change]
      rcases ih with e | e
      · exact Or.inr (congrArg Neg.neg e)
      · rw [e,neg_neg]
        exact Or.inl rfl
  intro t
  show decide ((bothSheets (both^[t+1] (raw4 a b))).1 = v) = _
  rw [Function.iterate_succ_apply',change,crossed]
  rcases cases' t with e | e <;> simp [e,ne]

theorem sumFails :
    both pairAndNext = pairAndNext ∧ bothSheets pairAndNext ≠ 0 ∧
    bothSheets (knockFirst (raw4 u u)) ≠ bothSheets (knockSecond (raw4 u u)) := by
  refine ⟨pairAndNext_stands_still,?_,?_⟩
  · intro e
    exact absurd (congrArg (fun w : GaussianInt × (ℤ × ℤ) => w.2.1) e) (by decide)
  · intro e
    exact absurd (congrArg (fun w : GaussianInt × (ℤ × ℤ) => w.2.2) e) (by decide)

variable {W : Type*} [AddCommGroup W] {J : Raw4 → W}

/-- It suffices to test only the aligned two-moment sums.
No two-torsion hypothesis or reverse direction is needed here. -/
theorem aligned (a : Adds J)
    (h : ∀ R, J (add4 R (both R)) = 0) (R : Raw4) :
    J (knockFirst R) = J (knockSecond R) := by
  have e := h (knockFirst R)
  have z : both (knockFirst R) = neg4 (knockSecond R) := by
    simp [both,knockFirst,knockSecond,knockA,knockB,neg4,neg1]
  rw [a,z,zero_of_adds a,← sub_eq_add_neg,sub_eq_zero] at e
  exact e

theorem alignedFixed (R : Raw4) : both (add4 R (both R)) = add4 R (both R) := by
  simp [both,knockFirst,knockSecond,knockA,knockB,add4,add1,add_comm]

end APFAuditor.Still297
