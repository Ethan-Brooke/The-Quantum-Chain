/-
name: APFSib_if_the_one_occupant_stands_in_the_others_re_entering_mark_a_whole_round_is_the_four_crossings_of_its_own_step_and_a_turn_of_either_is_a_turn_of_what_is_inside
title: If the one occupant stands in the other's re-entering mark, a whole round is the four crossings of its own step, and a turn of either is a turn of what is inside
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 19:49 and 19:53 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. One whole round of standing inside is, list for list, the four crossings of the one's own step, with what has crossed
    stepping and the second staying.
 2. What is inside is held at every step, and comes round by one step as it meets the second again.
 3. After a round, a turn of either is a turn of it, the same way round.
 4. Every round gives the same again: after N rounds, N times twice the product, up to one fixed number.
note: Read from Laws of Form, chapters 2 and 11. That two occupants at one place are related as two marks are is a reading, for the Auditor to class; so is the counting of the crossings. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatIsInsideTheFirstsReEnteringMarkAfterSomeOfItsOwnSteps
import Theorems.Thm_APFSib_the_second_stays_so_if_any_two_occupants_hold_something_every_two_hold_the_product_and_a_turn_of_either_is_a_turn_of_what_they_hold
import Definitions.Def_APFSib_WhatTwoOccupantsHoldWhenTheOneTakesItsRoundAndTheOtherStays

set_option autoImplicit false

namespace APFSib.StandsIn

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays

/-- **One whole round of standing inside is the four crossings of `OwnStep`, what has crossed stepping and the second staying.** -/
theorem one_round_inside (c : CtxN 1) (s : FamilyN 1) : inside c s 4 = round 0 1 c s := by
  have e : ∀ (b : Bool) (x : FamilyN 1), advance (arm b x) = arm b (advance x) := by intro b x; cases b <;> rfl
  have a : ∀ x y : FamilyN 1, advance (x ++ y) = advance x ++ advance y := fun x y => List.map_append ..
  simp only [inside, a, e, List.append_assoc]
  rfl

theorem inside_is_held (c : CtxN 1) {s : FamilyN 1} (h : settled s) (n : ℕ) : settled (inside c s n) := by
  induction n with
  | zero => intro c hc; cases hc
  | succ n ih => exact join (fixed ih) (signedArm _ h).1

/-- What is inside comes round by one step and meets the second again. -/
theorem inside_number (c : CtxN 1) {s : FamilyN 1} (h : settled s) (n : ℕ) :
    reading (inside c s (n + 1)) 0 = quarter * reading (inside c s n) 0 + sign ((at_ n c 0).2 3) * reading s 0 := by
  change reading (advance (inside c s n) ++ arm _ s) 0 = _
  rw [add, (signedArm _ h).2]
  have e := step (inside c s n) (inside_is_held c h n) 0
  change reading (advance (inside c s n)) 0 = _ at e
  rw [e]

theorem at_held (c : CtxN 1) (hc : ∀ k, held (c k)) (n : ℕ) : ∀ k, held (at_ n c k) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    intro k
    have e : at_ (n + 1) c = knockCtx (at_ n c) := Function.iterate_succ_apply' _ _ _
    rw [e]; exact (lag (at_ n c k) (ih k)).1

theorem at_add (m n : ℕ) (c : CtxN 1) : at_ (m + n) c = at_ m (at_ n c) := Function.iterate_add_apply _ _ _ _

/-- **A turn of either, for one that stands in the other,** after one whole round. -/
theorem a_turn_of_either_inside (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) :
    reading (inside (knockCtx c) s 4) 0 = quarter * reading (inside c s 4) 0 ∧
      reading (inside c (advance s) 4) 0 = quarter * reading (inside c s 4) 0 := by
  have kc : ∀ k, held (knockCtx c k) := fun k => (lag (c k) (hc k)).1
  have hs : settled [c] := by intro d hd; rw [List.mem_singleton.mp hd]; exact hc
  have ec : reading [knockCtx c] 0 = quarter * reading [c] 0 := step [c] hs 0
  have es : reading (advance s) 0 = quarter * reading s 0 := step s h 0
  rw [one_round_inside, one_round_inside, one_round_inside, only_the_carried_steps _ kc h, only_the_carried_steps c hc h,
    only_the_carried_steps c hc (fixed h), now c hc, now _ kc, ec, es]
  constructor <;> ring

/-- **Round after round it holds the same again.** After `N` whole rounds, `N` times twice the product, up to one fixed number. -/
theorem every_round_the_same (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) (N : ℕ) :
    reading (inside c s (4 * N)) 0 = N * ((2 * quarter ^ 3) * (reading [c] 0 * reading s 0)) := by
  have q2 : quarter * quarter = -1 := by decide
  have num : ∀ n, reading [at_ n c] 0 = quarter ^ n * reading [c] 0 := by
    intro n
    have hs : settled [c] := by intro d hd; rw [List.mem_singleton.mp hd]; exact hc
    have e : ∀ n, stepped n [c] = [at_ n c] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have a : stepped (n + 1) [c] = advance (stepped n [c]) := Function.iterate_succ_apply' _ _ _
        have b : at_ (n + 1) c = knockCtx (at_ n c) := Function.iterate_succ_apply' _ _ _
        rw [a, ih, b]; rfl
    have p := (stepped_number n hs).2
    rwa [e] at p
  induction N with
  | zero => simp only [inside, Nat.cast_zero, zero_mul]; exact of_nothing
  | succ N ih =>
    set d := at_ (4 * N) c with hd
    have dh := at_held c hc (4 * N)
    rw [← hd] at dh
    obtain ⟨m1, m2, m3, _⟩ := four_moments d dh
    have t : ∀ j, at_ (4 * N + j) c = at_ j d := by intro j; rw [Nat.add_comm, at_add]
    have dn : reading [d] 0 = reading [c] 0 := by
      rw [hd, num, pow_mul, show quarter ^ 4 = 1 by decide, one_pow, one_mul]
    rw [marks] at dn
    have x3 := inside_number c h (4 * N + 3)
    have x2 := inside_number c h (4 * N + 2)
    have x1 := inside_number c h (4 * N + 1)
    have x0 := inside_number c h (4 * N)
    rw [t 3, m3] at x3
    rw [t 2, m2] at x2
    rw [t 1, m1] at x1
    rw [← hd] at x0
    change reading (inside c s (4 * N + 3 + 1)) 0 = _
    rw [x3]
    change quarter * reading (inside c s (4 * N + 2 + 1)) 0 + _ = _
    rw [x2]
    change quarter * (quarter * reading (inside c s (4 * N + 1 + 1)) 0 + _) + _ = _
    rw [x1]
    rw [x0, ih, ← dn, show quarter ^ 3 = -quarter by decide]
    push_cast
    generalize sign ((d 0).2 3) = p
    generalize sign ((d 0).2 7) = q
    generalize reading s 0 = w
    linear_combination (-2 * (N : G) * quarter * (p + q * quarter) * w * (quarter * quarter - 1) + quarter * p * w + q * w) * q2

end APFSib.StandsIn
