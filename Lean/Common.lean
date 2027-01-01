/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Model
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Real.Star

/-!
**The fourth condition in its plainest words, a rival for each of the four, and what two are told by.**
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading Run Event State share)

variable {S : Type} [Fintype S] [DecidableEq S] {C : System S}

/-- **4. A common step.** Something can be done that goes with every step, other than nothing at all and turning every mark over. -/
def CommonStep (C : System S) (w : List C.Step) : Prop := GoesWithAll C w ∧ ¬ (∀ x, C.reads (C.go w x) = C.reads x) ∧ ¬ ∀ x p, C.reads (C.go w x) p = !C.reads x p

/-- **With the first and the third, a common step is half way over,** and no more is asked -/
theorem common_is_half_way (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) (h3 : OneMeasure C) (some : Nonempty S) (w : List C.Step) : CommonStep C w ↔ HalfWay C w := by
  classical
  constructor
  · rintro ⟨g, no, over⟩
    rw [← across_is_half_way h1 every h3 w some]
    refine ⟨g, ?_⟩
    by_contra each
    push Not at each
    obtain ⟨ρ, t, h⟩ := steps_rearrange h1 every w
    have stays : ∀ p, ρ p = p := fun p => by
      by_contra ne
      obtain ⟨x, hx⟩ := every fun _ => false; obtain ⟨y, hy⟩ := every fun q => decide (q = ρ p)
      have := each p x y (by rw [hx, hy]; simp [Ne.symm ne])
      rw [h, h, hx, hy] at this; revert this; cases t p <;> simp
    -- one or the other all along
    let A : S → S → ℝ := fun p q => if p = q then sg (!t p) else 0
    have dot : ∀ x y : C.X, table A (C.reads x) (C.reads y) = 2 * (same (C.reads x) (C.reads (C.go w y)) : ℝ) - Fintype.card S := fun x y => by
      rw [← sum_same, table]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [A, Ne.symm hq]) (by simp), h, stays]
      simp only [A, if_true]
      cases C.reads x p <;> cases C.reads y p <;> cases t p <;> simp [sg]
    obtain ⟨c, hc⟩ := h3 A (fun p q => by by_cases e : p = q <;> simp [A, e, Ne.symm]) fun s x y => by rw [dot, dot, g s y, h1]
    have eq : ∀ p, sg (!t p) = c := fun p => by have := hc p p; simpa [A] using this
    obtain ⟨p⟩ := some
    have all : ∀ q, t q = t p := fun q => by have := (eq q).trans (eq p).symm; revert this; cases t q <;> cases t p <;> simp [sg] <;> norm_num
    cases c' : t p
    · exact no fun x => by funext q; rw [h, stays, all, c']; simp
    · exact over fun x q => by rw [h, stays, all, c']; simp
  · rintro ⟨g, two⟩
    obtain ⟨p⟩ := some
    obtain ⟨x, -⟩ := every fun _ => false
    refine ⟨g, fun no => ?_, fun over => ?_⟩
    · have := two x p; rw [no, no] at this; cases C.reads x p <;> simp at this
    · have := two x p; rw [over, over] at this; cases C.reads x p <;> simp at this

variable [Minimal.Stages.Movers]

/-- **What the four conditions force, in their plainest words.** Any system of finitely many on-off marks in which (1) no step loses anything, (2) everything can be reached, (3) there is one measure, and (4) there is a common step.
Its marks are the outputs of `n` rings. The common step is the turn of them all. Every step turns rings and exchanges rings. And every event of the model has one made of the system's own steps, with the same share in every state -/
theorem the_model_is_forced (h1 : NothingLost C) (h2 : AllReached C) (h3 : OneMeasure C) {w : List C.Step} (h4 : CommonStep C w) (some : Nonempty S) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), 0 < n ∧ (∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a)) ∧
      (∀ s, ∃ u : Run n, ∀ x, shown e (C.reads (C.does s x)) = Minimal.Stages.run u (shown e (C.reads x))) ∧
      (∀ x y : Reading n, ∃ u, Own C e u ∧ Minimal.Stages.run u x = y) ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∀ (N : ℕ) (E : Event n), ∃ E' : Event n, (∀ S' ∈ E', ∀ u ∈ S', Own C e u) ∧ ∀ F : State n, share (k ^ 2 * N) E' F = share N E F := by
  have every := every_reading h2
  have hw := (common_is_half_way h1 every h3 some w).1 h4
  obtain ⟨n, e, he⟩ := rings h1 every hw
  have hn : 0 < n := by obtain ⟨p⟩ := some; exact Nat.pos_of_ne_zero fun h => by subst h; exact (e p).1.elim0
  obtain ⟨k, hk, all⟩ := does_all hn h1 every h3 hw e he
  refine ⟨n, e, hn, he, fun s => steps_are_runs h1 every hw e he [s], fun x y => ?_, k, hk, fun N E => every_share hk all N E⟩
  obtain ⟨o, rfl⟩ := shown_all e x; obtain ⟨o', rfl⟩ := shown_all e y
  obtain ⟨a, rfl⟩ := every o
  obtain ⟨v, rfl⟩ := h2.2 a o'
  obtain ⟨u, hu⟩ := steps_are_runs h1 every hw e he v
  exact ⟨u, ⟨v, hu⟩, (hu a).symm⟩

/-- the model meets the four, in these words, once it has a ring -/
theorem the_model_has_a_common_step {n : ℕ} (hn : 0 < n) : ∃ w, CommonStep (model n) w := by
  obtain ⟨h1, h2, h3, w, hw⟩ := the_model_meets_them n
  exact ⟨w, (common_is_half_way h1 (every_reading h2) h3 ⟨(⟨0, hn⟩, false)⟩ w).2 hw⟩

omit [Minimal.Stages.Movers] in
/-- **so such a system has an even number of marks** -/
theorem even_marks (h1 : NothingLost C) (h2 : AllReached C) (h3 : OneMeasure C) {w : List C.Step} (h4 : CommonStep C w) (some : Nonempty S) : Even (Fintype.card S) := by
  letI := Minimal.Stages.aMoverForEachTwo
  obtain ⟨n, e, -⟩ := the_model_is_forced h1 h2 h3 h4 some
  exact ⟨n, by rw [Fintype.card_congr e]; simp [mul_two]⟩

end Forcing
#print axioms Forcing.the_model_is_forced
#print axioms Forcing.the_model_has_a_common_step
