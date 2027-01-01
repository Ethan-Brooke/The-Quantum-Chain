/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperRaw
import RatesByTheirTotal
import RatesRescaled
import WhereAllCancels

/-!
Names for statements of the article: the form of every question that comes down to where the occupant is found, and what is told of rates that are given beforehand.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
variable {n m : ℕ} {O : Type} [DecidableEq O] [Fintype O]

/-- **every question that comes down to where it's found has quantum theory's form.** For each answer there is a matrix, their squares make a number in all, and the answer comes as often as the matrix says -/
theorem Plain.Raw.form_of_every_question {q : Runs (n + m) → Fin (n + m) → ℝ} (h : Plain.Raw Plain.Alike q) (four : 4 ≤ n + m) (A : Asking n m O) :
    ∃ (B : O → Matrix (Fin n) (Fin n) ℂ) (c : ℝ), ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      ∀ F : List (Place n), comes F ≠ 0 → ∀ o, A.share q (atStrips F) o = (star (comes F) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ comes F).re / ∑ o, (star (comes F) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ comes F).re := by
  obtain ⟨B, ⟨c, hc⟩, hB⟩ := A.asked.quantum_theorys_form
  refine ⟨B, c, hc, fun F F0 o => ?_⟩
  rw [h.no_trace.found_as_asked four A F F0 o]
  simp only [hB]

/-- and of `D` runs no way of asking names more than `n` right in all, said of how often the answers come -/
theorem Plain.Raw.no_question_does_better {q : Runs (n + m) → Fin (n + m) → ℝ} (h : Plain.Raw Plain.Alike q) (four : 4 ≤ n + m) (A : Asking n m O) {D : Type} [Fintype D] [DecidableEq D]
    (run : D → List (Place n)) (there : ∀ d, comes (run d) ≠ 0) (guess : O → D) : ∑ d, ∑ o with guess o = d, A.share q (atStrips (run d)) o ≤ n := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)) (A.no_such_way_does_better run guess)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun o _ => h.no_trace.found_as_asked four A (run d) (there d) o

omit [DecidableEq O] [Fintype O] in
/-- **on any number of strips it goes by the sums only,** as long as the same strips had a moment. So two that cancel leave nothing at a strip that has another moment -/
theorem Plain.Raw.only_the_sums {q : Runs n → Fin n → ℝ} (h : Plain.Raw Plain.Alike q) {x y : Runs n} (e : ∀ s, comesTo (x s) = comesTo (y s)) (there : ∀ s, x s = [] ↔ y s = []) : q x = q y := h.no_trace.only_the_sums e there
end Minimal.Stages.Own

namespace Paper
alias theorem201 := Minimal.Stages.Own.Plain.Raw.form_of_every_question
alias theorem202 := Minimal.Stages.Own.Plain.Raw.no_question_does_better
alias theorem203 := Minimal.Stages.Own.Totals.total_iff
alias theorem204 := Minimal.Stages.Own.Rates.failure
alias theorem205 := Minimal.Stages.Own.Rates.unchanged
alias theorem206 := Minimal.Stages.Own.Rates.boundary_rules
alias theorem207 := Minimal.Stages.Own.Plain.Raw.only_the_sums
end Paper
#print axioms Paper.theorem201
#print axioms Paper.theorem202
#print axioms Paper.theorem203
#print axioms Paper.theorem204
#print axioms Paper.theorem205
#print axioms Paper.theorem206
#print axioms Paper.theorem207
