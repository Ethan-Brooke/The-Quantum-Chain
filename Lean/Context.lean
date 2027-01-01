/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Undo
import Together

/-!
**What a reason for superposition gives.**
The reason: one strip cannot be asked by itself, because nothing exists without context, and there is nothing to measure it against. An occupant that is measured against nothing is in superposition.
-/
set_option autoImplicit false
open Forcing

namespace Undo

/-- **A strip by itself has no place.** Turning everything there is changes no fact. So what can be said of one strip, with nothing beside it, is the same at all four of its places -/
theorem alone_it_has_no_place {ρ : Type} (f : Bool × Bool → ρ) (h : ∀ s, f (Simple.turn s) = f s) (s s' : Bool × Bool) : f s = f s' := by
  have a := h (false, false); have b := h (true, false); have c := h (true, true); have d := h (false, true)
  change f (true, false) = f (false, false) at a
  change f (true, true) = f (true, false) at b
  change f (false, true) = f (true, true) at c
  have all : ∀ s, f s = f (false, false) := fun s => by
    rcases s with ⟨_ | _, _ | _⟩
    · rfl
    · exact c.trans (b.trans a)
    · exact a
    · exact b.trans a
  rw [all s, all s']

/-- and all four places together, added, leave nothing -/
theorem all_four_together_leave_nothing (w : ℂ) : w + Complex.I * w + Complex.I * (Complex.I * w) + Complex.I * (Complex.I * (Complex.I * w)) = 0 := by
  have : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (w + Complex.I * w) * this

/-- **One way at a time, and nothing erased: then there was no choice.** Any number of places, any number of ways. Each time one way happens, by plain chances. If something else, going by plain chances too, brings every start home for certain, then all the ways that ever happen do the same -/
theorem one_at_a_time_there_is_no_choice {A K : Type} [Fintype A] [Fintype K] (way : K → A → A) (p : K → ℝ) (pos : ∀ k, 0 ≤ p k) (one : ∑ k, p k = 1)
    (R : A → A → ℝ) (Rpos : ∀ j i, 0 ≤ R j i) (Rone : ∀ j, ∑ i, R j i = 1) (home : ∀ i, ∑ k, p k * R (way k i) i = 1) :
    ∀ k l, 0 < p k → 0 < p l → way k = way l := by
  classical
  have le : ∀ j i, R j i ≤ 1 := fun j i => by rw [← Rone j]; exact Finset.single_le_sum (fun i _ => Rpos j i) (Finset.mem_univ i)
  have sure : ∀ k i, 0 < p k → R (way k i) i = 1 := fun k i hk => by
    have z : ∑ k, p k * (1 - R (way k i) i) = 0 := by simp only [mul_sub, mul_one, Finset.sum_sub_distrib, one, home i, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (pos k) (sub_nonneg.2 (le _ _))).1 z k (Finset.mem_univ k)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hk.ne'
    · linarith
  have uniq : ∀ j i i', R j i = 1 → R j i' = 1 → i = i' := fun j i i' h h' => by
    by_contra c
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, i'}) (f := R j) fun a _ _ => Rpos j a
    rw [Finset.sum_pair c, Rone, h, h'] at this; norm_num at this
  intro k l hk hl
  have inj : Function.Injective (way k) := fun i i' e => uniq (way k i) i i' (sure k i hk) (e ▸ sure k i' hk)
  funext i
  obtain ⟨i', e⟩ := (Finite.injective_iff_surjective.1 inj) (way l i)
  have : i' = i := uniq (way l i) i' i (e ▸ sure k i' hk) (sure l i hl)
  rw [this] at e; exact e

/-- **Together there is a choice, and it comes home.** The strips exchanged and stepped once are never as they were. Yet there and back, the four ways together tell the start, twice over -/
theorem together_there_is_a_choice {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {V : Finset (A × Bool) → ℝ} {ε : ℝ} (h : ∀ K, V K = ε * K.card)
    (σ : A → A) (s : ∀ a, σ (σ a) = a) (x : A × Bool → Bool) : out σ x ≠ x ∧ ToldAlike V [x, out σ x, back σ x, back σ (out σ x)] [x, x] := by
  refine ⟨fun e => ?_, together_it_comes_home h σ s x⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  have e1 := congrFun e (a, false); have e2 := congrFun e (σ a, true)
  simp [out, onward, exch, s] at e1 e2
  rw [e2] at e1; cases c : x (a, false) <;> simp [c] at e1

/-- **One question for all the ways is not enough. It has to be one bill.** Put the same question to each way and keep the answers, not saying whose they are. That still tells apart two lots of the same net -/
theorem the_answers_have_to_be_one_bill : ∃ F G : List (Bool → Bool), (∀ p, net F p = net G p) ∧ ∃ e, ¬ (F.map fun x => same x e).Perm (G.map fun x => same x e) := by
  refine ⟨[fun _ => true, fun _ => false], [fun b => b, fun b => !b], fun p => by cases p <;> simp [net, sg], fun _ => true, by decide⟩

end Undo
#print axioms Undo.alone_it_has_no_place
#print axioms Undo.all_four_together_leave_nothing
#print axioms Undo.one_at_a_time_there_is_no_choice
#print axioms Undo.together_there_is_a_choice
#print axioms Undo.the_answers_have_to_be_one_bill
