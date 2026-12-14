/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 648; not gated, not reviewed)
name: APFOccupant_the_heading_turn_by_latch_copies_needs_a_third_register_that_keeps_a_record_or_is_erased_by_reversible_flips_it_needs_neither
title: The heading turn by latch copies needs a third register, which keeps a record of the turn or is erased; by
 reversible flips it needs neither
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 07:05 Pacific: "Get to work on you Mr todo list"; item B20 (d) of
 Sib's list of 2026-12-12 22:56, from MSG builder 364 §3 (d): "with one buffer stage per output and two phases, a
 constructive realisation", left untyped by Auditor 160. A context of two held rings read by its four outputs (ring
 A's marks 3 and 7, then ring B's), as in pass 646; a held state is fixed by its outputs (pass 647). E4's own step
 on its outputs copies one latch into the other, plain one way and crossed the other (pass 645): a copy writes one
 output from another and loses what the target held.
status: PROVED (standard axioms).
statement: (1) On any finite set of states, a composite with a step that is not one to one anywhere in it is not
 one to one. (2) A copy of one output into another (the target takes a function of the source) is not one to one.
 (3) The heading turn on the four outputs (A takes B turned over, B takes A) is one to one. (4) So the heading turn
 is no composite of steps on the four outputs with a copy among them: two rings alone cannot be turned by copies.
 With a third register of two marks (a buffer): (5) the three copy phases, buffer from A, A from B crossed, B from
 the buffer (six copies, one mark each), give the heading turn on the rings for every starting buffer; (6) and leave
 the buffer holding A's old outputs: from any starting buffer some ring state ends with the buffer changed, while
 not taking the turn leaves it as it was; (7) a step that turns the rings and keeps the buffer as it was, for every
 buffer, is one to one, so it has no copy in it; (8) a seventh and eighth step writing the buffer blank end with
 the buffer blank, an erasure that is not one to one. (9) By flips instead (a mark turned over when another is
 drawn, or turned over outright), four steps for each output, one mark each, no buffer, give the heading turn, and
 (10) each flip undoes itself.
note: Read: the heading turn between two rings is a swap with a turn. By E4's own kind of move, a latch copy, it needs
 a third register, and that register then keeps a record of the turn having been taken (a party with a record,
 R 179 clause 3) unless it is erased, and erasing is the step that is not one to one. By reversible flips, the
 controlled knocks of pass 644, it needs neither. This is the familiar contrast between copy and erase and
 reversible computation (Landauer, Bennett), here on four marks. The flips' middle states are not output
 rearrangements, so they are not holds; pass 644 and Auditor 160 say the same of the shears. Nothing here is a
 physical coupling, a control circuit, a native step or a bill, and nothing here derives record 193. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFOccupant.TurnByCopies

/-- **1.** On a finite set of states, a composite with a step that is not one to one is not one to one. -/
theorem a_composite_with_a_step_not_one_to_one_is_not_one_to_one {α : Type*} [Finite α] (h1 c h2 : α → α)
    (hc : ¬ Function.Injective c) : ¬ Function.Injective (h2 ∘ c ∘ h1) := by
  intro hg
  have hch : Function.Injective (c ∘ h1) := Function.Injective.of_comp hg
  have hh1 : Function.Injective h1 := Function.Injective.of_comp hch
  have hs : Function.Surjective h1 := (Finite.injective_iff_surjective).mp hh1
  apply hc
  intro x y hxy
  obtain ⟨x', rfl⟩ := hs x
  obtain ⟨y', rfl⟩ := hs y
  exact congrArg h1 (hch hxy)

/-- **2.** A copy of one output into another is not one to one. -/
theorem a_copy_is_not_one_to_one {n : ℕ} (t s : Fin n) (hts : t ≠ s) (f : Bool → Bool) :
    ¬ Function.Injective (fun x : Fin n → Bool => Function.update x t (f (x s))) := by
  intro h
  have e : (fun x : Fin n → Bool => Function.update x t (f (x s))) (fun _ => false) =
      (fun x : Fin n → Bool => Function.update x t (f (x s))) (Function.update (fun _ => false) t true) := by
    dsimp only
    rw [Function.update_of_ne hts.symm, Function.update_idem]
  have := congrFun (h e) t
  simp at this

/-- **3.** The heading turn on the four outputs is one to one. -/
theorem the_heading_turn_on_the_outputs_is_one_to_one :
    Function.Injective (fun x : Fin 4 → Bool => (![!(x 2), !(x 3), x 0, x 1] : Fin 4 → Bool)) := by
  apply Function.LeftInverse.injective (g := fun y : Fin 4 → Bool => (![y 2, y 3, !(y 0), !(y 1)] : Fin 4 → Bool))
  intro x
  funext i
  fin_cases i <;> simp

/-- **4.** So the heading turn on the four outputs is no composite of steps with a copy among them. -/
theorem the_heading_turn_is_no_composite_with_a_copy (h1 h2 : (Fin 4 → Bool) → (Fin 4 → Bool)) (t s : Fin 4)
    (hts : t ≠ s) (f : Bool → Bool) :
    (fun x : Fin 4 → Bool => (![!(x 2), !(x 3), x 0, x 1] : Fin 4 → Bool)) ≠
      h2 ∘ (fun x : Fin 4 → Bool => Function.update x t (f (x s))) ∘ h1 := by
  intro e
  exact a_composite_with_a_step_not_one_to_one_is_not_one_to_one _ _ _ (a_copy_is_not_one_to_one t s hts f)
    (e ▸ the_heading_turn_on_the_outputs_is_one_to_one)

/-- **5.** With a buffer (marks 4 and 5): buffer from A, A from B crossed, B from the buffer, six copies of one mark
each, give the heading turn on the rings and leave A's old outputs in the buffer, for every starting buffer. -/
theorem three_copy_phases_through_a_buffer_give_the_heading_turn (x : Fin 6 → Bool) :
    (fun y : Fin 6 → Bool => Function.update y 3 (y 5)) ((fun y : Fin 6 → Bool => Function.update y 2 (y 4))
      ((fun y : Fin 6 → Bool => Function.update y 1 (!(y 3))) ((fun y : Fin 6 → Bool => Function.update y 0 (!(y 2)))
        ((fun y : Fin 6 → Bool => Function.update y 5 (y 1)) ((fun y : Fin 6 → Bool => Function.update y 4 (y 0))
          x))))) =
      ![!(x 2), !(x 3), x 0, x 1, x 0, x 1] := by
  funext i
  fin_cases i <;> simp [Function.update]

/-- **6.** The buffer keeps a record: from any starting buffer, some ring state ends with the buffer changed. -/
theorem the_buffer_keeps_a_record_of_the_turn (u3 u7 : Bool) :
    ∃ x : Fin 6 → Bool, x 4 = u3 ∧ x 5 = u7 ∧
      ((![!(x 2), !(x 3), x 0, x 1, x 0, x 1] : Fin 6 → Bool) 4 ≠ u3) := by
  refine ⟨![!u3, false, false, false, u3, u7], rfl, rfl, ?_⟩
  cases u3 <;> simp

/-- **7.** A step that turns the rings and keeps the buffer as it was, for every buffer, is one to one, so no
composite with a copy in it is that step. -/
theorem turning_the_rings_and_keeping_every_buffer_has_no_copy_in_it (h1 h2 : (Fin 6 → Bool) → (Fin 6 → Bool))
    (t s : Fin 6) (hts : t ≠ s) (f : Bool → Bool) :
    (fun x : Fin 6 → Bool => (![!(x 2), !(x 3), x 0, x 1, x 4, x 5] : Fin 6 → Bool)) ≠
      h2 ∘ (fun x : Fin 6 → Bool => Function.update x t (f (x s))) ∘ h1 := by
  intro e
  have hinj : Function.Injective
      (fun x : Fin 6 → Bool => (![!(x 2), !(x 3), x 0, x 1, x 4, x 5] : Fin 6 → Bool)) := by
    apply Function.LeftInverse.injective
      (g := fun y : Fin 6 → Bool => (![y 2, y 3, !(y 0), !(y 1), y 4, y 5] : Fin 6 → Bool))
    intro x
    funext i
    fin_cases i <;> simp
  exact a_composite_with_a_step_not_one_to_one_is_not_one_to_one _ _ _ (a_copy_is_not_one_to_one t s hts f) (e ▸ hinj)

/-- **8.** Writing the buffer blank after the three phases ends with the buffer blank; that writing is an
erasure, not one to one. -/
theorem erasing_the_buffer_ends_it_blank_and_is_not_one_to_one (x : Fin 6 → Bool) :
    (fun y : Fin 6 → Bool => Function.update (Function.update y 4 false) 5 false)
        (![!(x 2), !(x 3), x 0, x 1, x 0, x 1] : Fin 6 → Bool) =
      ![!(x 2), !(x 3), x 0, x 1, false, false] ∧
    ¬ Function.Injective (fun y : Fin 6 → Bool => Function.update (Function.update y 4 false) 5 false) := by
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> simp [Function.update]
  · intro h
    have e : (fun y : Fin 6 → Bool => Function.update (Function.update y 4 false) 5 false) (fun _ => false) =
        (fun y : Fin 6 → Bool => Function.update (Function.update y 4 false) 5 false) (Function.update (fun _ => false) 4 true) := by
      funext i
      fin_cases i <;> simp [Function.update]
    have := congrFun (h e) 4
    simp at this

/-- **9.** By flips, no buffer: for each output, A flipped by B, B flipped by A, A flipped by B, then A turned over;
four steps of one mark each give the heading turn. -/
theorem four_flips_for_each_output_give_the_heading_turn_with_no_buffer (x : Fin 4 → Bool) :
    (fun y : Fin 4 → Bool => Function.update y 1 (!(y 1))) ((fun y : Fin 4 → Bool => Function.update y 1 (xor (y 1) (y 3)))
      ((fun y : Fin 4 → Bool => Function.update y 3 (xor (y 3) (y 1))) ((fun y : Fin 4 → Bool => Function.update y 1 (xor (y 1) (y 3)))
        ((fun y : Fin 4 → Bool => Function.update y 0 (!(y 0))) ((fun y : Fin 4 → Bool => Function.update y 0 (xor (y 0) (y 2)))
          ((fun y : Fin 4 → Bool => Function.update y 2 (xor (y 2) (y 0))) ((fun y : Fin 4 → Bool => Function.update y 0 (xor (y 0) (y 2)))
            x))))))) =
      ![!(x 2), !(x 3), x 0, x 1] := by
  funext i
  fin_cases i <;> simp [Function.update] <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

/-- **10.** Each flip undoes itself: a mark flipped by another twice, or turned over twice, is as it was. -/
theorem each_flip_undoes_itself {n : ℕ} (t s : Fin n) (hts : t ≠ s) (x : Fin n → Bool) :
    Function.update (Function.update x t (xor (x t) (x s))) t
        (xor (Function.update x t (xor (x t) (x s)) t) (Function.update x t (xor (x t) (x s)) s)) = x ∧
      Function.update (Function.update x t (!(x t))) t (!(Function.update x t (!(x t)) t)) = x := by
  refine ⟨?_, ?_⟩
  · funext i
    by_cases hi : i = t
    · subst hi
      simp only [Function.update_self, Function.update_of_ne hts.symm]
      cases x i <;> cases x s <;> rfl
    · simp [Function.update_of_ne hi]
  · funext i
    by_cases hi : i = t
    · subst hi; simp
    · simp [Function.update_of_ne hi]

end APFOccupant.TurnByCopies
