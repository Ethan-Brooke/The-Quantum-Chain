/-
name: APFSib_with_the_ones_way_crossing_the_others_mark_through_a_round_and_the_second_left_where_it_is_the_two_hold_the_product_or_nothing
title: With the one's way crossing the other's mark through a round, and the second left where it is, the two hold the product or nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet acab7f48d, e398d79ef and 6f220effb (MSG Sib 651 to 653), 21 December 2026; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The round is held. Only what has crossed steps: twice the product, the same way round.
 2. Only the second steps: twice the product with the first mirrored, the opposite rule.
 3. Neither steps, or both do: nothing is held.
 4. With the second left where it is, the opposite rule needs what has crossed to go back a step for each step.
 5. The product row is not nothing, for a held first and a second whose number is not nought.
note: That a pair is so made is a premise. The number of record 243, P6, the shared turn and the exchange are not used. That the second stays is record 245, the author on "own", 21 December 2026, 19:40 and 19:48. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOnesWayCrossingTheOthersMarkAtEachMomentOfItsReEntry
import Theorems.Thm_APFAuditor_a_family_counted_by_a_held_rings_two_marks_one_knock_apart_has_the_product_as_its_number_and_three_knocks_apart_the_mirrored_product
import Definitions.Def_APFAuditor_AHeldFamilyMadeFromTheTwoMarksOfOneHeldRing

set_option autoImplicit false

namespace APFSib.OwnStep

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

theorem stepped_number (n : ℕ) {s : FamilyN 1} (h : settled s) :
    settled (stepped n s) ∧ reading (stepped n s) 0 = quarter ^ n * reading s 0 := by
  induction n with
  | zero => exact ⟨h, by simp [stepped]⟩
  | succ n ih =>
    have e : stepped (n + 1) s = advance (stepped n s) := Function.iterate_succ_apply' _ _ _
    rw [e]
    refine ⟨fixed ih.1, ?_⟩
    change reading ((stepped n s).map knockCtx) 0 = _
    rw [step _ ih.1, ih.2, pow_succ]; ring

theorem crossing_number (u v : ℕ) (c : CtxN 1) {s : FamilyN 1} (h : settled s) (n : ℕ) :
    settled (crossing u v c s n) ∧ reading (crossing u v c s n) 0 =
      sign ((at_ n c 0).2 3) * (quarter ^ (u * n + v * (3 - n)) * reading s 0) := by
  have p := stepped_number (u * n + v * (3 - n)) h
  have q := signedArm ((at_ n c 0).2 3) p.1
  exact ⟨q.1, by unfold crossing; rw [q.2, p.2]⟩

/-- The round is held. -/
theorem round_is_held (u v : ℕ) (c : CtxN 1) {s : FamilyN 1} (h : settled s) : settled (round u v c s) :=
  join (crossing_number u v c h 0).1 (join (crossing_number u v c h 1).1 (join (crossing_number u v c h 2).1
    (crossing_number u v c h 3).1))

/-- The first's one mark over its four moments: `p`, not `q`, not `p`, `q`, where `p` and `q` are its two marks at the start. -/
theorem four_moments (c : CtxN 1) (hc : ∀ k, held (c k)) :
    sign ((at_ 1 c 0).2 3) = -sign ((c 0).2 7) ∧ sign ((at_ 2 c 0).2 3) = -sign ((c 0).2 3) ∧
      sign ((at_ 3 c 0).2 3) = sign ((c 0).2 7) ∧ sign ((at_ 3 c 0).2 7) = -sign ((c 0).2 3) := by
  have hs : settled [c] := by intro d hd; rw [List.mem_singleton.mp hd]; exact hc
  have k1 : ∀ d : CtxN 1, (∀ k, held (d k)) → (∀ k, held (knockCtx d k)) ∧
      sign ((knockCtx d 0).2 3) = -sign ((d 0).2 7) ∧ sign ((knockCtx d 0).2 7) = sign ((d 0).2 3) := by
    intro d hd
    have hds : settled [d] := by intro e he; rw [List.mem_singleton.mp he]; exact hd
    have l : (knockCtx d 0).2 7 = (d 0).2 3 := (lag (d 0) (hd 0)).2
    have e := step [d] hds 0
    change reading [knockCtx d] 0 = _ at e
    rw [marks, marks, l] at e
    refine ⟨fun k => (lag (d k) (hd k)).1, ?_, by rw [l]⟩
    have r := congrArg Zsqrtd.re e
    revert r
    cases (knockCtx d 0).2 3 <;> cases (d 0).2 3 <;> cases (d 0).2 7 <;> decide
  obtain ⟨h1, a1, b1⟩ := k1 c hc
  obtain ⟨h2, a2, b2⟩ := k1 _ h1
  obtain ⟨_, a3, b3⟩ := k1 _ h2
  refine ⟨a1, ?_, ?_, ?_⟩
  · change sign ((knockCtx (knockCtx c) 0).2 3) = _; rw [a2, b1]
  · change sign ((knockCtx (knockCtx (knockCtx c)) 0).2 3) = _; rw [a3, b2, a1, neg_neg]
  · change sign ((knockCtx (knockCtx (knockCtx c)) 0).2 7) = _; rw [b3, a2, b1]

section

variable (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s)

include hc h

theorem round_number (u v : ℕ) : reading (round u v c s) 0 =
    (sign ((c 0).2 3) * (quarter ^ (v * 3) - quarter ^ (u * 2 + v)) +
      sign ((c 0).2 7) * (quarter ^ (u * 3) - quarter ^ (u + v * 2))) * reading s 0 := by
  obtain ⟨m1, m2, m3, _⟩ := four_moments c hc
  unfold round
  rw [add, add, add, (crossing_number u v c h 0).2, (crossing_number u v c h 1).2, (crossing_number u v c h 2).2,
    (crossing_number u v c h 3).2, m1, m2, m3]
  change sign ((c 0).2 3) * _ + _ = _
  simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.add_zero, Nat.mul_one, Nat.reduceSub]
  ring

/-- **Only what has crossed steps: the same way round.** Twice the product of the two numbers, the first's as it is now. -/
theorem only_the_carried_steps : reading (round 0 1 c s) 0 = 2 * (reading [at_ 3 c] 0 * reading s 0) := by
  obtain ⟨_, _, m3, m4⟩ := four_moments c hc
  rw [round_number c hc h, marks, m3, m4]
  have q2 : quarter ^ 2 = -1 := by decide
  have q3 : quarter ^ 3 = -quarter := by decide
  simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, pow_zero, pow_one, q2, q3]
  ring

/-- **Only the second steps: opposite.** Twice the product with the first's number read in the mirror. -/
theorem only_the_second_steps : reading (round 1 0 c s) 0 = 2 * (star (reading [c] 0) * reading s 0) := by
  rw [round_number c hc h, marks]
  have q2 : quarter ^ 2 = -1 := by decide
  have q3 : quarter ^ 3 = -quarter := by decide
  have sk : star quarter = -quarter := by decide
  have ss (b : Bool) : star (sign b) = sign b := by cases b <;> decide
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, pow_zero, pow_one, q2, q3, star_add, star_mul, ss, sk]
  ring

/-- **Neither steps: nothing is held.** -/
theorem neither_steps : reading (round 0 0 c s) 0 = 0 := by
  rw [round_number c hc h]; simp

/-- **Both step: nothing is held.** This is the common knock, taken on everything at once. -/
theorem both_step : reading (round 1 1 c s) 0 = 0 := by
  rw [round_number c hc h]; simp

/-- **To be opposite with the second left where it is, what has crossed would have to go back a step for each step of the first**
(three forward are one back). Two for each step holds nothing. -/
theorem carried_backwards_is_opposite :
    reading (round 0 3 c s) 0 = 2 * (star (reading [at_ 3 c] 0) * reading s 0) ∧ reading (round 0 2 c s) 0 = 0 := by
  obtain ⟨_, _, m3, m4⟩ := four_moments c hc
  have q1 : quarter ^ 9 = quarter := by decide
  have q2 : quarter ^ 3 = -quarter := by decide
  have q3 : quarter ^ 6 = -1 := by decide
  have q4 : quarter ^ 2 = -1 := by decide
  have q5 : quarter ^ 4 = 1 := by decide
  have sk : star quarter = -quarter := by decide
  have ss (b : Bool) : star (sign b) = sign b := by cases b <;> decide
  constructor
  · rw [round_number c hc h, marks, m3, m4]
    simp only [Nat.reduceMul, Nat.zero_mul, Nat.zero_add, pow_zero, q1, q2, q3, star_add, star_mul, star_neg, ss, sk]
    ring
  · rw [round_number c hc h]
    simp only [Nat.reduceMul, Nat.zero_mul, Nat.zero_add, pow_zero, q3, q4, q5]
    ring

/-- **So with the second left where it is when the first takes its own step, the two hold the product or nothing.** -/
theorem own_step_gives_the_product_or_nothing (v : ℕ) (hv : v = 0 ∨ v = 1) (hne : reading (round 0 v c s) 0 ≠ 0) :
    reading (round 0 v c s) 0 = 2 * (reading [at_ 3 c] 0 * reading s 0) := by
  rcases hv with rfl | rfl
  · exact absurd (neither_steps c hc h) hne
  · exact only_the_carried_steps c hc h

end

/-- The statements are not empty: any held context and any held family with a number that is not nought hold something. -/
theorem not_nothing (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) (hs : reading s 0 ≠ 0) :
    reading (round 0 1 c s) 0 ≠ 0 := by
  rw [only_the_carried_steps c hc h, marks]
  have a : ∀ x y : Bool, sign x + sign y * quarter ≠ 0 := by decide
  exact mul_ne_zero (by decide) (mul_ne_zero (a _ _) hs)

end APFSib.OwnStep
