/-
name: APFAuditor_four_held_entries_can_add_to_nought_the_factor_two_is_two_equal_halves_and_beside_the_mark_reads_as_in_the_mark_unless_b_is_marked_and_the_inside_is_not
title: Four held entries can add to nought, the factor two is two equal halves, and beside the mark reads as in the mark unless b is marked and the inside is not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (264 and 265), Closet branches auditor/264-56ee33d1 and auditor/265-6885e33d, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. If what has crossed does not step, a settled context paired with itself gives four held entries of total nought.
 2. The rule that always gives nought meets both turn equations and the change-over.
 3. When what has crossed steps, the first two crossings and the last two give the same number, so the whole is twice it.
 4. The form with b beside reads as the form with b in the mark exactly when b reads blank or the inside reads marked.
note: On record 245 and Sib's SecondStays and OneSide. So P10's first sentence serves for "something is held" only if to hold pairs means that some pair's number is not nought. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_beside_the_mark_and_in_the_mark_are_one_form_where_the_whole_space_re_enters_the_mark_and_at_each_of_four_ways_of_standing_a_turn_of_either_is_a_turn_of_it
import Definitions.Def_APFSib_BInTheMarkBBesideTheMarkAndTheFourWaysOfStandingAtTheFirstsMarks

set_option autoImplicit false

namespace Auditor264

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.OneSide

/-- Four held entries, even when the total is zero. -/
theorem cancellation (c : CtxN 1) (hc : ∀ k, held (c k)) :
    settled (round 0 0 c [c]) ∧ (round 0 0 c [c]).length = 4 ∧ reading (round 0 0 c [c]) 0 = 0 := by
  have hs : settled [c] := by intro d hd; rw [List.mem_singleton.mp hd]; exact hc
  have l (b : Bool) : (arm b [c]).length = 1 := by cases b <;> rfl
  refine ⟨round_is_held 0 0 c hs, ?_, neither_steps c hc hs⟩
  unfold APFSib.OwnStep.round
  have w (n : ℕ) : (crossing 0 0 c [c] n).length = 1 := by
    unfold crossing
    rw [Nat.zero_mul, Nat.zero_mul]
    exact l _
  rw [List.length_append, List.length_append, List.length_append, w, w, w, w]

/-- Zero transport satisfies the numerical equations as well. -/
theorem zero_law (t s : FamilyN 1) (ht : settled t) (hs : settled s) :
    reading (held_together 0 (advance t) s) 0 = quarter * reading (held_together 0 t s) 0 ∧
    reading (held_together 0 t (advance s)) 0 = quarter * reading (held_together 0 t s) 0 ∧
    reading (held_together 0 t s) 0 = reading (held_together 0 s t) 0 := by
  have p := the_number 0 0 (fun c hc s hs => by rw [neither_steps c hc hs]; ring)
  rw [(p _ _ (fixed ht) hs).2, (p _ _ ht (fixed hs)).2, (p _ _ ht hs).2, (p _ _ hs ht).2]
  simp

/-- The factor two counts two equal readings at the same cut. -/
theorem both_halves (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) :
    reading (crossing 0 1 c s 0 ++ crossing 0 1 c s 1) 0 = reading [at_ 3 c] 0 * reading s 0 ∧
    reading (crossing 0 1 c s 2 ++ crossing 0 1 c s 3) 0 = reading [at_ 3 c] 0 * reading s 0 := by
  obtain ⟨m1,m2,m3,m4⟩ := four_moments c hc
  have m0 : at_ 0 c = c := rfl
  have q2 : quarter ^ 2 = -1 := by decide
  have q3 : quarter ^ 3 = -quarter := by decide
  rw [add, add, (crossing_number 0 1 c h 0).2, (crossing_number 0 1 c h 1).2,
    (crossing_number 0 1 c h 2).2, (crossing_number 0 1 c h 3).2, m0, m1, m2, m3, marks, m3, m4]
  simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.reduceSub, q2, q3, pow_one, pow_zero]
  constructor <;> ring

section

open LawsOfForm

/-- Sibling placement masks the inside value exactly in the marked/false case. -/
theorem boundary (ρ : Nat → Bool) (b f : Expr) (n : ℕ) :
    eval ρ ((beside_the_mark b)^[n] (.beside f b)) = eval ρ ((in_the_mark b)^[n] f) ↔
    eval ρ b = false ∨ eval ρ ((in_the_mark b)^[n] f) = true := by
  rw [beside_and_in_are_one_form, eval]
  cases eval ρ b <;> cases eval ρ ((in_the_mark b)^[n] f) <;> decide

theorem marked_example :
    eval (fun _ => false) (beside_the_mark eMarked (.beside .blank eMarked)) = true ∧
    eval (fun _ => false) (in_the_mark eMarked .blank) = false := by decide

end

end Auditor264
