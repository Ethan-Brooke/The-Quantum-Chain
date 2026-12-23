/-
name: APFSib_beside_the_mark_and_in_the_mark_are_one_form_where_the_whole_space_re_enters_the_mark_and_at_each_of_four_ways_of_standing_a_turn_of_either_is_a_turn_of_it
title: Beside the mark and in the mark are one form where the whole space re-enters the mark, and at each of four ways of standing a turn of either is a turn of it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 19:49 and 19:53 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. In the calculus, b beside a mark that the whole space re-enters is, at every depth, b in the mark, with b beside.
 2. On the held ring the second may stand at either of the first's two marks, crossed or not. Over a round all four hold
    the same, up to a turn of the whole.
 3. At every one of the four, a turn of either is a turn of what they hold, the same way round.
note: On the author's question of 19:51. That to be at the first's place is to be in the space that re-enters its mark is left as a reading. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_BInTheMarkBBesideTheMarkAndTheFourWaysOfStandingAtTheFirstsMarks
import Theorems.Thm_APFSib_if_the_one_occupant_stands_in_the_others_re_entering_mark_a_whole_round_is_the_four_crossings_of_its_own_step_and_a_turn_of_either_is_a_turn_of_what_is_inside
import Definitions.Def_APFSib_WhatIsInsideTheFirstsReEnteringMarkAfterSomeOfItsOwnSteps

set_option autoImplicit false

namespace APFSib.OneSide

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn

section calculus

open LawsOfForm

/-- **Beside and in are one form.** At every depth the space with `b` beside the mark is the mark with `b` in it, and `b` beside. -/
theorem beside_and_in_are_one_form (b f : Expr) (n : ℕ) :
    (beside_the_mark b)^[n] (.beside f b) = .beside ((in_the_mark b)^[n] f) b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

end calculus

theorem standing_is_held (inner crossed : Bool) (c : CtxN 1) {s : FamilyN 1} (h : settled s) (n : ℕ) :
    settled (standing inner crossed c s n) := by
  induction n with
  | zero => intro c hc; cases hc
  | succ n ih => exact join (fixed ih) (signedArm _ h).1

theorem standing_number (inner crossed : Bool) (c : CtxN 1) {s : FamilyN 1} (h : settled s) (n : ℕ) :
    reading (standing inner crossed c s (n + 1)) 0 =
      quarter * reading (standing inner crossed c s n) 0 + sign (mark_at inner crossed (at_ n c)) * reading s 0 := by
  change reading (advance (standing inner crossed c s n) ++ arm _ s) 0 = _
  rw [add, (signedArm _ h).2]
  have e := step (standing inner crossed c s n) (standing_is_held inner crossed c h n) 0
  change reading (advance (standing inner crossed c s n)) 0 = _ at e
  rw [e]

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by revert a b; decide

/-- **All four ways of standing hold the same, up to a turn of the whole.** -/
theorem every_way_of_standing_is_one (inner crossed : Bool) (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1}
    (h : settled s) : reading (standing inner crossed c s 4) 0 =
      turn_of_the_whole inner crossed * ((2 * quarter ^ 3) * (reading [c] 0 * reading s 0)) := by
  have lagn : ∀ n, (at_ (n + 1) c 0).2 7 = (at_ n c 0).2 3 := by
    intro n
    have e : at_ (n + 1) c = knockCtx (at_ n c) := Function.iterate_succ_apply' _ _ _
    rw [e]; exact (lag (at_ n c 0) (at_held c hc n 0)).2
  obtain ⟨m1, m2, m3, _⟩ := four_moments c hc
  have z : reading (standing inner crossed c s 0) 0 = 0 := of_nothing
  have q2 : quarter * quarter = -1 := by decide
  rw [standing_number inner crossed c h 3, standing_number inner crossed c h 2, standing_number inner crossed c h 1,
    standing_number inner crossed c h 0, z, marks]
  cases inner
  · simp only [mark_at, turn_of_the_whole, Bool.false_eq_true, if_false, sign_xor, m1, m2, m3]
    have z0 : (at_ 0 c 0).2 3 = (c 0).2 3 := rfl
    rw [z0]
    linear_combination (sign crossed * reading s 0 * (-quarter * sign ((c 0).2 3) - sign ((c 0).2 7)
      - 2 * sign ((c 0).2 7) * (quarter * quarter - 1))) * q2
  · simp only [mark_at, turn_of_the_whole, if_true, sign_xor, lagn 0, lagn 1, lagn 2, m1, m2]
    have z0 : (at_ 0 c 0).2 7 = (c 0).2 7 := rfl
    have z1 : (at_ 0 c 0).2 3 = (c 0).2 3 := rfl
    rw [z0, z1]
    linear_combination (sign crossed * reading s 0 * (sign ((c 0).2 3) + quarter * sign ((c 0).2 7))
      * (-2 * quarter ^ 4 + 2 * quarter ^ 2 - 1)) * q2

/-- **So at every way of standing, a turn of either is a turn of what they hold, the same way round.** None is the opposite rule. -/
theorem a_turn_of_either_at_every_way (inner crossed : Bool) (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1}
    (h : settled s) :
    reading (standing inner crossed (knockCtx c) s 4) 0 = quarter * reading (standing inner crossed c s 4) 0 ∧
      reading (standing inner crossed c (advance s) 4) 0 = quarter * reading (standing inner crossed c s 4) 0 := by
  have kc : ∀ k, held (knockCtx c k) := fun k => (lag (c k) (hc k)).1
  have hs : settled [c] := by intro d hd; rw [List.mem_singleton.mp hd]; exact hc
  have ec : reading [knockCtx c] 0 = quarter * reading [c] 0 := step [c] hs 0
  have es : reading (advance s) 0 = quarter * reading s 0 := step s h 0
  rw [every_way_of_standing_is_one _ _ _ kc h, every_way_of_standing_is_one _ _ c hc h,
    every_way_of_standing_is_one _ _ c hc (fixed h), ec, es]
  constructor <;> ring

end APFSib.OneSide
