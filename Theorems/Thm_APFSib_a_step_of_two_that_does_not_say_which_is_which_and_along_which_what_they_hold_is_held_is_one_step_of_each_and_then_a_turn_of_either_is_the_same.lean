/-
name: APFSib_a_step_of_two_that_does_not_say_which_is_which_and_along_which_what_they_hold_is_held_is_one_step_of_each_and_then_a_turn_of_either_is_the_same
title: A step of two that does not say which is which, and along which what they hold is held, is one step of each, and then a turn of either is the same
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the own step of the two need not be picked, Closet 7facc3823, 22 December 2026, on the author's word to him of 21:48, "Read it again"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. as_many_of_each: of the sixteen steps, p of the one and q of the other, those that do not say which is which are p = q.
 2. none_or_both: two of those four are no step of the joint, and the other two are one step of each.
 3. the_step_need_not_be_picked: if a reading adds, reads something, and is held along such a step, then the step is one of each, a turn of either is one and the same change, a step of both turns it over,
    and it is read off the fold.
 4. said_of_the_joint_alone_it_is_not_enough: one forward and the other back is also the same change of the joint with the two changed over, and along it the mirror re-enters.
 5. one_forward_and_one_back, the_other_steps_ask_nothing: what stands still along each of the rest.
 6. for_one_it_is_a_theorem: a number on one ring that is as it was after its own step is nought.
note: That the step does not say which is which, that something is held, and that sums are held along the step are premises. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheSixteenStepsOfTwoAndAStepThatDoesNotSayWhichIsWhich
import Theorems.Thm_APFSib_what_the_fold_leaves_out_of_a_raw_joint_is_what_is_as_it_was_after_both_step_and_if_what_two_hold_re_enters_then_a_turn_of_either_is_the_same
import Definitions.Def_APFSib_BothOfTwoStepRawJointsSideBySideAndAReadingThatReEntersWhenBothStep

set_option autoImplicit false

namespace APFSib.TheTwosOwnStep

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.Basement APFSib.WhatStandsStill

/-- Four own steps of either are none, so these sixteen are all there are. -/
theorem four_steps_are_none (R : Raw4) : knockFirst^[4] R = R ∧ knockSecond^[4] R = R := by
  constructor <;> (simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, knockFirst, knockSecond, knockA, knockB]; simp)

theorem changed_over_is_the_other_pair (x y : Num4) : changeOver (raw4 x y) = raw4 y x := by
  simp only [changeOver, raw4, over1, rawOf]
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp <;> ring

theorem changed_over_the_steps_change_places (R : Raw4) :
    knockFirst (changeOver R) = changeOver (knockSecond R) ∧ knockSecond (changeOver R) = changeOver (knockFirst R) := by
  constructor <;> rfl

theorem it_is_that_step_of_their_joint (p q : Fin 4) (x y : Num4) :
    step p q (raw4 x y) = raw4 (stepOfTwo p q (x, y)).1 (stepOfTwo p q (x, y)).2 := by
  have one : ∀ (n : ℕ) (x y : Num4), knockFirst^[n] (raw4 x y) = raw4 (quarter^[n] x) y := by
    intro n; induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      have e : knockFirst (raw4 x y) = raw4 (quarter x) y := by
        refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [knockFirst, knockA, raw4, rawOf, top, bottom, quarter]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, ih]
  have two : ∀ (n : ℕ) (x y : Num4), knockSecond^[n] (raw4 x y) = raw4 x (quarter^[n] y) := by
    intro n; induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      have e : knockSecond (raw4 x y) = raw4 x (quarter y) := by
        refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [knockSecond, knockB, raw4, rawOf, top, bottom, quarter]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, ih]
  rw [step, two, one, stepOfTwo]

/-- **A step that does not say which is which is as many steps of the one as of the other.** -/
theorem as_many_of_each (p q : Fin 4) : SaysNotWhich (stepOfTwo p q) ↔ p = q := by
  constructor
  · intro h
    have t := congrArg Prod.fst (h ⟨1,0,0,0⟩ ⟨1,0,0,0⟩)
    have t1 := congrArg Num4.r t; have t2 := congrArg Num4.x t
    revert t1 t2
    fin_cases p <;> fin_cases q <;> decide
  · rintro rfl x y; rfl

/-- Of those four, two are no step at all, and the other two are one and the same: each has taken one. -/
theorem none_or_both (p : Fin 4) : (∀ R, step p p R = R) ∨ (∀ R, step p p R = both R) := by
  fin_cases p
  · left; intro R; rfl
  · right; intro R; rfl
  · left; intro R; refine Raw4.ext ?_ ?_ ?_ ?_ <;> simp [step, knockFirst, knockSecond, knockA, knockB]
  · right; intro R; refine Raw4.ext ?_ ?_ ?_ ?_ <;> simp [step, both, knockFirst, knockSecond, knockA, knockB]

section

variable {W : Type*} [AddCommGroup W]

theorem still_holds_nothing {Rec : Type*} {allows : Rec → Raw4 → Prop} {K : Finset Rec} {S : Raw4 → Raw4} {J : Raw4 → W}
    (h : IsHeldAlong allows K S J) (R : Raw4) (still : S R = R) : J R = 0 := by
  by_contra n
  obtain ⟨d, -, re⟩ := h R n
  apply re_entering_does_not_stand_still re
  simp [still]

/-- **The step need not be picked.** Let two occupants hold something, let a sum be held as the sum, and let what they
hold be held along some step of theirs that does not say which is which. Then that step is one step of each, together;
and a turn of either is one and the same change of what they hold, on all sixteen coordinates. -/
theorem the_step_need_not_be_picked {Rec : Type*} {allows : Rec → Raw4 → Prop} {K : Finset Rec} {J : Raw4 → W}
    (a : Adds J) (something : ∃ R, J R ≠ 0) (p q : Fin 4) (blind : SaysNotWhich (stepOfTwo p q))
    (h : IsHeldAlong allows K (step p q) J) :
    (∀ R, step p q R = both R) ∧ (∀ R, J (knockFirst R) = J (knockSecond R)) ∧ (∀ R, J (both R) = -J R) ∧
    ∀ R S, fold4 R = fold4 S → J R = J S := by
  obtain rfl := (as_many_of_each p q).1 blind
  rcases none_or_both p with e | e
  · exfalso
    obtain ⟨R, n⟩ := something
    exact n (still_holds_nothing h R (e R))
  · have e' : step p p = both := funext e
    have h' : IsHeld allows K J := by rw [e'] at h; exact h
    exact ⟨e, a_turn_of_either a h', both_is_a_half_turn a h', it_is_read_off_the_joint a h'⟩

end

/-- **Said of the joint alone it is not enough.** One forward and the other back is the same map of the raw joint with
the two changed over, for two steps back are two steps on. Along it the mirror re-enters and the product stands still.
So the condition has to be said of what each of the two does. -/
theorem said_of_the_joint_alone_it_is_not_enough :
    (∀ R, step 1 3 (changeOver R) = changeOver (step 1 3 R)) ∧ (∀ R, mirror (step 1 3 R) = -mirror R) ∧
    ∀ R, fold4 (step 1 3 R) = fold4 R := by
  refine ⟨fun R => ?_, fun R => ?_, fun R => ?_⟩
  · refine Raw4.ext ?_ ?_ ?_ ?_ <;> simp [step, changeOver, over1, knockFirst, knockSecond, knockA, knockB]
  · refine Prod.ext ?_ ?_ <;> simp [step, mirror, knockFirst, knockSecond, knockA, knockB]
  · refine Prod.ext ?_ ?_ <;> ext <;> simp [step, fold4, numOf, fold, knockFirst, knockSecond, knockA, knockB] <;> ring

/-- One forward and the other back: what stands still is what the mirror leaves out, so the product would be the part
not held. So it matters that the two step the same way round. For one own step of each, that is the installed "one
orientation, the same in every occupant". -/
theorem one_forward_and_one_back (x : Joint) : knockA (knockB (knockB (knockB x))) = x ↔ back x = (0, 0) := by
  constructor
  · intro h
    have h1 := congrArg Joint.a h; have h2 := congrArg Joint.b h
    simp only [knockA, knockB] at h1 h2
    refine Prod.ext ?_ ?_ <;> simp only [back] <;> omega
  · intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [back] at h1 h2
    ext <;> simp only [knockA, knockB] <;> omega

/-- The rest: unless as many of each, or as many forward of the one as back of the other, nothing but nought stands
still. Then being held along it asks nothing, and the mirror passes. -/
theorem the_other_steps_ask_nothing (p q : Fin 4) (n1 : p ≠ q) (n2 : p.val + q.val ≠ 4) (R : Raw4)
    (still : step p q R = R) : R = ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩ := by
  have h0 := congrArg Raw4.b00 still; have h1 := congrArg Raw4.b01 still
  have h2 := congrArg Raw4.b10 still; have h3 := congrArg Raw4.b11 still
  have k : ∀ x : Joint, knockA^[p.val] (knockB^[q.val] x) = x → x = ⟨0,0,0,0⟩ := by
    intro x h
    have a := congrArg Joint.a h; have b := congrArg Joint.b h; have c := congrArg Joint.c h; have d := congrArg Joint.d h
    fin_cases p <;> fin_cases q <;> first | exact absurd rfl n1 | exact absurd rfl n2 | (simp [knockA, knockB] at a b c d; ext <;> simp <;> omega)
  have b0 : ∀ (m : ℕ) (T : Raw4), (knockFirst^[m] T).b00 = knockA^[m] T.b00 ∧ (knockFirst^[m] T).b01 = knockA^[m] T.b01 ∧
      (knockFirst^[m] T).b10 = knockA^[m] T.b10 ∧ (knockFirst^[m] T).b11 = knockA^[m] T.b11 := by
    intro m; induction m with
    | zero => intro T; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ m ih => intro T; rw [Function.iterate_succ_apply]; simp only [Function.iterate_succ_apply]; exact ih _
  have b1 : ∀ (m : ℕ) (T : Raw4), (knockSecond^[m] T).b00 = knockB^[m] T.b00 ∧ (knockSecond^[m] T).b01 = knockB^[m] T.b01 ∧
      (knockSecond^[m] T).b10 = knockB^[m] T.b10 ∧ (knockSecond^[m] T).b11 = knockB^[m] T.b11 := by
    intro m; induction m with
    | zero => intro T; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ m ih => intro T; rw [Function.iterate_succ_apply]; simp only [Function.iterate_succ_apply]; exact ih _
  unfold step at h0 h1 h2 h3
  rw [(b0 _ _).1, (b1 _ _).1] at h0
  rw [(b0 _ _).2.1, (b1 _ _).2.1] at h1
  rw [(b0 _ _).2.2.1, (b1 _ _).2.2.1] at h2
  rw [(b0 _ _).2.2.2, (b1 _ _).2.2.2] at h3
  exact Raw4.ext (k _ h0) (k _ h1) (k _ h2) (k _ h3)

/-- **For one occupant it is a theorem, sums and all.** A number held on a ring that is as it was after the ring's own
step is nought. So for one there is nothing to ask. Auditor 297A shows that for two there is: `bothSheets` passes on
every pair and fails on a sum. -/
theorem for_one_it_is_a_theorem (z : GaussianInt) (still : (⟨0, 1⟩ : GaussianInt) * z = z) : z = 0 := by
  have h1 := congrArg Zsqrtd.re still; have h2 := congrArg Zsqrtd.im still
  simp at h1 h2
  apply Zsqrtd.ext <;> simp <;> omega

end APFSib.TheTwosOwnStep
