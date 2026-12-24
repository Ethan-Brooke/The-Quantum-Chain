/-
name: APFBuilder_a_ring_that_does_not_say_who_stepped_is_everybodys_or_nobodys_with_no_owner_named_and_held_it_turns_by_the_sum_though_a_ring_for_the_difference_is_there_too
title: A ring that does not say who stepped is everybody's or nobody's with no owner named, and held it turns by the sum, though a ring for the difference is there too
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. says_not_who_iff: a ring at the place does not say who stepped exactly when the two steps do one thing to it.
 2. no_owner_is_needed: so it is everybody's, or nobody's, or everybody's the other way round.
 3. an_owner_leaves_four, the_difference_is_a_ring_too: where every ring belongs to some of the two (record 247) the difference is not among the four; but there is a ring for it, which belongs to neither and says
    who stepped.
 4. held_so_everybodys: a ring that does not say who, takes its one step or stays, and is held, turns by the sum.
note: It answers Sib's finding of 10:14 that day. That no ring says who stepped is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ARingAtAPlaceOfTwoAndWhatEachStepDoesToIt
import Theorems.Thm_APFBuilder_if_who_stepped_has_no_side_given_what_two_held_before_and_hold_after_then_what_they_hold_is_the_sum_and_the_difference_gives_it_a_side
import Definitions.Def_APFBuilder_AStepOfOneOfTwoWithWhatTheyHeldBeforeItAndHoldAfter

set_option autoImplicit false

namespace APFBuilder.TheTwoHalves

open APFSib.TheForkOnAnyRings APFBuilder.WhoSteppedHasNoSide APFPaper1.RecordOccupant

variable {m n : ℕ}

/-- **1. Who stepped is open exactly when the two steps do one thing to it.** -/
theorem says_not_who_iff (z : Turns m n → ZMod 4) (s t : ZMod 4) (h : Turning z s t) : SaysNotWho z ↔ s = t := by
  constructor
  · intro o
    obtain ⟨_, ⟨y, b⟩, hy, e⟩ := o (0, true)
    have b0 : b = false := e
    have q := hy _ (Finset.mem_singleton_self _)
    have q1 : z y = z 0 := congrArg Prod.fst q
    have q2 : z (y + step b) = z (0 + one₁) := congrArg Prod.snd q
    rw [b0] at q2
    have q3 : z y + t = z 0 + s := (h y).2.symm.trans (q2.trans (h 0).1)
    rw [q1] at q3; exact (add_left_cancel q3).symm
  · rintro rfl ⟨x, b⟩
    have c : ∀ b, z (x + step b) = z x + s := fun b => by cases b; exacts [(h x).2, (h x).1]
    refine ⟨⟨(x, true), fun w hw => ?_, rfl⟩, ⟨(x, false), fun w hw => ?_, rfl⟩⟩ <;> rw [Finset.mem_singleton.1 hw] <;>
      exact Prod.ext rfl ((c _).trans (c _).symm)

/-- **2. So with B06's word, everybody's or nobody's needs no owner.** Let a ring at the place take its one step or stay, or go back, at a step
of either. If it does not say who stepped it is everybody's, or nobody's, or everybody's the other way round. -/
theorem no_owner_is_needed (z : Turns m n → ZMod 4) (s t : ZMod 4) (h : Turning z s t) (hs : s = 1 ∨ s = 0 ∨ s = -1)
    (o : SaysNotWho z) : Everybodys z ∨ Nobodys z ∨ Turning z (-1) (-1) := by
  have e := (says_not_who_iff z s t h).1 o
  subst e
  rcases hs with rfl | rfl | rfl
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-- **3. An owner alone leaves four.** Let the ring take its one step at a step of whoever it belongs to, and stay at a step of whoever it does
not. The difference is not among the four. -/
theorem an_owner_leaves_four (z : Turns m n → ZMod 4) (a b : Bool) (h : Turning z (if a then 1 else 0) (if b then 1 else 0)) :
    (SaysNotWho z ↔ a = b) ∧ ¬ Turning z 1 (-1) := by
  refine ⟨(says_not_who_iff z _ _ h).trans (by cases a <;> cases b <;> decide), fun d => ?_⟩
  have := (h 0).2.symm.trans (d 0).2
  have := add_left_cancel this
  revert this; cases b <;> decide

/-- **4. But a ring for the difference is there to be had.** One turn of the first less one turn of the second is a ring at the place, by its
turns; it belongs to neither, and it does say who. So "every ring at the place has an owner" is a premise. -/
theorem the_difference_is_a_ring_too [NeZero m] [NeZero n] :
    let z : Turns m n → ZMod 4 := fun x => x.1 0 - x.2 0
    Turning z 1 (-1) ∧ ¬ SaysNotWho z := by
  intro z
  have h : Turning z 1 (-1) := fun x =>
    ⟨show x.1 0 + 1 - (x.2 0 + 0) = x.1 0 - x.2 0 + 1 by ring, show x.1 0 + 0 - (x.2 0 + 1) = x.1 0 - x.2 0 + -1 by ring⟩
  exact ⟨h, fun o => absurd ((says_not_who_iff z _ _ h).1 o) (by decide)⟩

/-- **5. The two halves together.** A ring at the place that does not say who stepped, that takes its one step or stays, and that is held, so
that some step moves it, is everybody's: after `k` steps of the first and `l` of the second it has turned `k + l`. -/
theorem held_so_everybodys (z : Turns m n → ZMod 4) (s t : ZMod 4) (h : Turning z s t) (hs : s = 1 ∨ s = 0) (o : SaysNotWho z)
    (moves : ∃ x b, z (x + step b) ≠ z x) : Everybodys z ∧ ∀ x (k l : ℕ), z (x + k • one₁ + l • one₂) = z x + k + l := by
  have e := (says_not_who_iff z s t h).1 o
  subst e
  have s1 : s = 1 := hs.resolve_right fun q => by
    obtain ⟨x, b, hx⟩ := moves
    subst q
    cases b
    · exact hx (((h x).2).trans (add_zero _))
    · exact hx (((h x).1).trans (add_zero _))
  subst s1
  refine ⟨h, fun x k l => ?_⟩
  have a : ∀ (k : ℕ) x, z (x + k • one₁) = z x + k := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [succ_nsmul, ← add_assoc, (h _).1, ih]; push_cast; ring
  have b : ∀ (l : ℕ) x, z (x + l • one₂) = z x + l := by
    intro l; induction l with
    | zero => intro x; simp
    | succ l ih => intro x; rw [succ_nsmul, ← add_assoc, (h _).2, ih]; push_cast; ring
  rw [b, a]

end APFBuilder.TheTwoHalves
