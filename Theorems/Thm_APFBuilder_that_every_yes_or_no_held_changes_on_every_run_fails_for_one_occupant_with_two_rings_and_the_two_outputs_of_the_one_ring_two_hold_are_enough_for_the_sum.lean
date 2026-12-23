/-
name: APFBuilder_that_every_yes_or_no_held_changes_on_every_run_fails_for_one_occupant_with_two_rings_and_the_two_outputs_of_the_one_ring_two_hold_are_enough_for_the_sum
title: That every yes or no held changes on every run fails for one occupant with two rings, and the two outputs of the one ring two hold are enough for the sum
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, a test of the second of the two reasons that Sib's page of 08:37 gives for the sum; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. what_tells_how_two_rings_stand_fails: any reading that tells how a ring of the one stands to a ring of the other fails `ChangesOnEveryRun`, joint or not.
 2. one_occupant_with_two_rings: so it fails for one occupant with two rings whose outputs are all read. How the one ring stands to the other is at rest on the occupant's own step (record 247), and changes on one
    run and not on another where the rings are re-entered one at a time (record 144).
 3. the_ring_they_hold_decides: let what two hold be joint, and let `JointRing` be a ring that it tells and that the first's step turns a quarter. It is the sum exactly when each of that ring's two outputs changes
    on every run on which both go on stepping.
 4. an_occupants_own_rings_pass, how_two_rings_stand_does_not: a ring of one occupant's own passes that test, and how two rings stand to each other does not.
 5. there_is_such_a_ring, and_in_the_difference_too: there is such a ring for the sum and for the difference.
note: So "every" is not had from record 250 alone. That the ring two hold together is a ring at the place, and so is held, and that no order is fixed between their steps, are premises. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheOneRingThatTwoHoldTogetherAndItsTwoOutputsOnEveryRun
import Theorems.Thm_APFSib_for_any_number_of_rings_each_what_two_hold_leaves_no_ring_a_side_exactly_when_it_is_every_sum_of_their_turns_or_every_difference_and_any_of_five_says_the_sum
import Definitions.Def_APFSib_WhatTwoOccupantsWithAnyNumberOfRingsHoldAsTheWholeProfileOfAReading

set_option autoImplicit false

namespace APFBuilder.TheRingTheyHold

open APFSib.TheForkOnAnyRings

variable {m n : ℕ} {X : Type*}

theorem in_turn_is_endless : Endless inTurn :=
  ⟨fun N => ⟨2 * N, by omega, by simp [inTurn]⟩, fun N => ⟨2 * N + 1, by omega, by simp [inTurn]⟩⟩

theorem next_true {w : ℕ → Bool} {k : ℕ} (h : w k = true) : (after w (k + 1) : Turns m n) = after w k + one₁ := by
  show after w k + (if w k then one₁ else one₂) = _; rw [h]; rfl

theorem next_false {w : ℕ → Bool} {k : ℕ} (h : w k = false) : (after w (k + 1) : Turns m n) = after w k + one₂ := by
  show after w k + (if w k then one₁ else one₂) = _; rw [h]; rfl

/-- In turn, anything that a step of the first moves on by one and a step of the second moves back by one goes to and fro. -/
theorem to_and_fro (ρ : Turns m n → ZMod 4) (h₁ : ∀ x, ρ (x + one₁) = ρ x + 1) (h₂ : ∀ x, ρ (x + one₂) = ρ x - 1) (x : Turns m n)
    (k : ℕ) : ρ (x + after inTurn k) = if k % 2 = 0 then ρ x else ρ x + 1 := by
  induction k with
  | zero => show ρ (x + 0) = _; rw [add_zero]; rfl
  | succ k ih =>
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · have t : inTurn k = true := by simp [inTurn, e]
        have e' : ¬ (k + 1) % 2 = 0 := by omega
        rw [next_true t, ← add_assoc, h₁, ih, if_pos e, if_neg e']
      · have t : inTurn k = false := by simp [inTurn, e]
        have e' : (k + 1) % 2 = 0 := by omega
        have e'' : ¬ k % 2 = 0 := by omega
        rw [next_false t, ← add_assoc, h₂, ih, if_neg e'', if_pos e']; ring

/-- **1. Whatever tells how a ring of the one stands to a ring of the other fails the test.** It need not be joint. So the test fails for
one occupant with both rings, whether its rings are read each by itself or against each other. -/
theorem what_tells_how_two_rings_stand_fails (r : Turns m n → X) (i : Fin m) (j : Fin n)
    (tells : ∀ x y, held r x = held r y → x.1 i - x.2 j = y.1 i - y.2 j) : ¬ ChangesOnEveryRun r := by
  intro c
  let ρ : Turns m n → ZMod 4 := fun x => x.1 i - x.2 j
  have h₁ : ∀ x, ρ (x + one₁) = ρ x + 1 := fun x => by show x.1 i + 1 - (x.2 j + 0) = x.1 i - x.2 j + 1; ring
  have h₂ : ∀ x, ρ (x + one₂) = ρ x - 1 := fun x => by show x.1 i + 0 - (x.2 j + 1) = x.1 i - x.2 j - 1; ring
  have z : ρ 0 = 0 := by show (0 : ZMod 4) - 0 = 0; decide
  obtain ⟨k, hk⟩ := c (fun x => out true (ρ x)) (fun x y e => congrArg (out true) (tells x y e))
    ⟨fun _ => true, 2, by
      have a : ρ (after (fun _ => true) 2) = 2 := by
        rw [next_true rfl, h₁, next_true rfl, h₁]; show ρ 0 + 1 + 1 = 2; rw [z]; decide
      show out true (ρ (after (fun _ => true) 2)) ≠ out true (ρ 0)
      rw [a, z]; decide⟩ inTurn in_turn_is_endless.1 in_turn_is_endless.2
  refine hk ?_
  show out true (ρ (after inTurn k)) = out true (ρ 0)
  have q := to_and_fro ρ h₁ h₂ 0 k
  rw [zero_add] at q
  rw [q, z]; split <;> decide

/-- **2. So "held, and none left out" does not give it.** Take one occupant with two rings, and read the outputs of each. How the one ring
stands to the other is a yes or no its context can make. On the occupant's own step, which every ring of its own takes (record 247), it is
at rest, so it does not re-enter. And if the rings are re-entered one at a time (record 144), it changes on one run and not on another. -/
theorem one_occupant_with_two_rings : ∃ d : Turns 1 1 → Bool, (∃ x y, d x ≠ d y) ∧ (∀ x, d (x + one₁ + one₂) = d x) ∧
    (∀ x, ¬ APFSib.Basement.ReEnters fun k => d ((fun y => y + one₁ + one₂)^[k] x)) ∧ ¬ ChangesOnEveryRun (fun x : Turns 1 1 => x) := by
  have rest : ∀ x : Turns 1 1, out true ((x + one₁ + one₂).1 0 - (x + one₁ + one₂).2 0) = out true (x.1 0 - x.2 0) := fun x => by
    congr 1; show x.1 0 + 1 + 0 - (x.2 0 + 0 + 1) = _; ring
  refine ⟨fun x => out true (x.1 0 - x.2 0), ⟨0, (fun _ => 2, fun _ => 0), by decide⟩, rest, fun x h => ?_, ?_⟩
  · have := h 0
    have cr : ∀ b : Bool, LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal b)) = !b := by decide
    rw [cr] at this
    have e := rest x
    revert this
    show ¬ out true ((x + one₁ + one₂).1 0 - (x + one₁ + one₂).2 0) = !out true (x.1 0 - x.2 0)
    rw [e]; cases out true (x.1 0 - x.2 0) <;> decide
  · refine what_tells_how_two_rings_stand_fails _ 0 0 fun x y e => ?_
    have := congrFun e 0
    rw [show x = y by simpa [held] using this]

/-- **3. The two outputs of that one ring decide.** What the two hold together is joint, and the ring they hold is held: then it is the
sum. And only then. -/
theorem the_ring_they_hold_decides [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) (ρ : Turns m n → ZMod 4)
    (j : JointRing r ρ) : IsSum r ↔ RingHeld ρ := by
  constructor
  · intro s x w _ b
    have h₂ : ∀ x, ρ (x + one₂) = ρ x + 1 := fun x => by
      rw [← j.steps x]
      refine j.told _ _ ((s _ _).2 fun i i' => ?_)
      show x.1 i + 0 + (x.2 i' + 1) = x.1 i + 1 + (x.2 i' + 0); ring
    have go : ∀ k, ρ (x + after w (k + 1)) = ρ (x + after w k) + 1 := fun k => by
      cases t : w k
      · rw [next_false t, ← add_assoc, h₂]
      · rw [next_true t, ← add_assoc, j.steps]
    refine ⟨2, ?_⟩
    have a : ρ (x + after w 2) = ρ x + 1 + 1 := by rw [go, go]; show ρ (x + 0) + 1 + 1 = _; rw [add_zero]
    rw [a]
    generalize ρ x = a
    revert a b; decide
  · intro q
    refine (the_fork r h).resolve_right fun d => ?_
    have h₂ : ∀ x, ρ (x + one₂) = ρ x - 1 := fun x => by
      have : ρ (x + one₂ + one₁) = ρ x := j.told _ _ ((d _ _).2 fun i i' => by
        show x.1 i + 0 + 1 - (x.2 i' + 1 + 0) = x.1 i - x.2 i'; ring)
      rw [j.steps] at this
      rw [← this]; ring
    have rest : ∀ a : ZMod 4, ∃ b, out b (a + 1) = out b a := by decide
    obtain ⟨b, hb⟩ := rest (ρ 0)
    obtain ⟨k, hk⟩ := q 0 inTurn in_turn_is_endless b
    refine hk ?_
    rw [to_and_fro ρ j.steps h₂]
    split
    · rfl
    · exact hb

/-- on a run on which the first goes on taking its step, any ring of its own is turned as far as you like -/
theorem as_far_as_you_like (w : ℕ → Bool) (h : ∀ N, ∃ k, N ≤ k ∧ w k = true) (i : Fin m) (t : ℕ) :
    ∃ k, (after w k : Turns m n).1 i = t := by
  induction t with
  | zero => exact ⟨0, by show (0 : ZMod 4) = _; simp⟩
  | succ t ih =>
      obtain ⟨k, hk⟩ := ih
      classical
      have ex : ∃ l, k ≤ l ∧ w l = true := h k
      have still : ∀ l, k ≤ l → l ≤ Nat.find ex → (after w l : Turns m n).1 i = t := by
        intro l kl
        induction l, kl using Nat.le_induction with
        | base => exact fun _ => hk
        | succ l kl il =>
            intro le
            have f : w l = false := by
              have := Nat.find_min ex (show l < Nat.find ex by omega)
              simpa [kl] using this
            rw [next_false f]
            show (after w l : Turns m n).1 i + 0 = _
            rw [add_zero]; exact il (by omega)
      refine ⟨Nat.find ex + 1, ?_⟩
      rw [next_true (Nat.find_spec ex).2]
      show (after w (Nat.find ex) : Turns m n).1 i + 1 = _
      rw [still _ (Nat.find_spec ex).1 le_rfl]; push_cast; rfl

/-- **4. An occupant's own rings pass it.** So this test, unlike the other, does not shut out what one occupant holds. -/
theorem an_occupants_own_rings_pass (i : Fin m) : RingHeld (fun x : Turns m n => x.1 i) := by
  intro x w e b
  obtain ⟨k, hk⟩ := as_far_as_you_like (n := n) w e.1 i 2
  refine ⟨k, ?_⟩
  show out b (x.1 i + (after w k : Turns m n).1 i) ≠ out b (x.1 i)
  rw [hk]
  generalize x.1 i = a
  revert a b; decide

/-- **5. How two rings stand to each other is not held so,** of one occupant or of two. -/
theorem how_two_rings_stand_does_not (i : Fin m) (j : Fin n) : ¬ RingHeld (fun x : Turns m n => x.1 i - x.2 j) := by
  intro q
  obtain ⟨k, hk⟩ := q 0 inTurn in_turn_is_endless true
  refine hk ?_
  have z := to_and_fro (fun x : Turns m n => x.1 i - x.2 j) (fun x => by show x.1 i + 1 - (x.2 j + 0) = x.1 i - x.2 j + 1; ring)
    (fun x => by show x.1 i + 0 - (x.2 j + 1) = x.1 i - x.2 j - 1; ring) 0 k
  refine (congrArg (out true) z).trans ?_
  show out true (if k % 2 = 0 then (0 : ZMod 4) - 0 else 0 - 0 + 1) = out true (0 - 0)
  split <;> decide

/-- Where what they hold is the sum, there is such a ring at every pair of rings. -/
theorem there_is_such_a_ring (r : Turns m n → X) (s : IsSum r) (i : Fin m) (j : Fin n) : JointRing r fun x => x.1 i + x.2 j :=
  ⟨fun _ _ e => (s _ _).1 e i j, fun x => by show x.1 i + 1 + (x.2 j + 0) = x.1 i + x.2 j + 1; ring⟩

/-- And where it is the difference, there is one as well. So a joint ring is there in both cases, and is no choice between them. -/
theorem and_in_the_difference_too (r : Turns m n → X) (d : IsDifference r) (i : Fin m) (j : Fin n) : JointRing r fun x => x.1 i - x.2 j :=
  ⟨fun _ _ e => (d _ _).1 e i j, fun x => by show x.1 i + 1 - (x.2 j + 0) = x.1 i - x.2 j + 1; ring⟩

end APFBuilder.TheRingTheyHold
