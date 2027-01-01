/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalClauses2
import MinimalClauses5
import MinimalFarEnd

/-!
**The chain's closing theorem, clause by clause, on the minimal page.** The names of the clauses are the chain's own, and none is left out.
They are the items of the soundness theorem of Paper 5 (Theorem 38.1), under four readings that are set down in the chain.
-/

set_option autoImplicit false

open Matrix hiding vec
open Complex
open scoped ComplexOrder

namespace Minimal.Stages

variable [Movers]

/-- **the chain's closing theorem,** clause by clause, for members of every size -/
structure ClosingClauses : Prop where
  /-- any reading is there, and any run and test from it is a trial that goes: an output drawn costs one, and there is room for the bill and for what follows -/
  trials : ∀ n : ℕ, (∀ x : Reading n, ∃ P : Page n, P.book = ∅ ∧ P.reads = x) ∧ ∀ (e : Reading n) (u : Run n) (P : Page n), P.book = ∅ → Goes (trial (u ++ test e)) P ∧
    (left (trial (u ++ test e)) P).book = marked (run (test e) (run u P.reads)) ∧ ∀ w, (left (trial (u ++ test e) ++ w) P).book.card ≤ 2 * n
  /-- the formal sums of runs map onto every complex matrix, and lose exactly the sums that nothing tells from nought -/
  readout : ∀ n : ℕ, (∀ A : Matrix (Fin n) (Fin n) ℂ, ∃ c : Run n →₀ ℝ, (c.sum fun u a => a • mat1 u) = A) ∧ ∀ c : Run n →₀ ℝ, (c.sum fun u a => a • mat1 u) = 0 ↔ c ∈ null n
  /-- the complex sound form -/
  sound : ∀ n : ℕ, Target.ComplexSoundTarget (fragment n) (Matrix (Fin n) (Fin n) ℂ)
  /-- two members compose by the whole tensor product, and on a state of each the share of both is the product of the shares -/
  members : ∀ m n : ℕ, (∃ R : Target.CompositeRep (theTwo m n), Target.KTensor R) ∧
    ∀ (q : Question m) (q' : Question n) (z : Question (m * n)), asks z.1.1 z.1.2 = beside (asks q.1.1 q.1.2) (asks q'.1.1 q'.1.2) → ∀ (F : State m) (G : State n), Live F → Live G →
      share z.1.1 z.1.2 (pairStates F G) = share q.1.1 q.1.2 F * share q'.1.1 q'.1.2 G
  /-- a question keeps what is positive positive beside every reference and raises no trace; a change is a channel; and states, measurements and channels are approached, and not reached -/
  far_end : ∀ n : ℕ, (∀ q : Question n, Positive (actMap q.1.1 q.1.2) ∧ ∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → (act q.1.1 q.1.2 R).trace.re ≤ R.trace.re) ∧
    Target.ProcessRep (Stages.sound n) (changes n) ∧ Target.StrongTargetAsRuled (fragment n) (changes n)
  /-- and every channel, on every state at once -/
  channels : ∀ (n r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ δ : ℝ, 0 < δ →
    ∃ p : Change n, ∀ F, Live F → ∀ a b, ‖density (made p.1.2 F) a b - (∑ i, K i * density F * (K i)ᴴ) a b‖ < δ

theorem closing_clauses : ClosingClauses where
  trials n := ⟨(clauses1 n).every_reading, fun e u P h => by
    obtain ⟨a, b, -⟩ := trial_does (u ++ test e) P h
    exact ⟨a, by rw [b, run_append], fun w => there_is_room _ _⟩⟩
  readout n := (clauses2 n).every_matrix
  sound := complex_sound
  members m n := ⟨the_two_compose m n, fun q q' z hz F G hF hG => by
    have e := share_eq z.1.1 z.1.2 (live_pairs hF hG)
    rw [hz, density_pairs, beside_mul, beside_trace, ← share_eq _ _ hF, ← share_eq _ _ hG] at e
    exact_mod_cast e⟩
  far_end n := ⟨fun q => ⟨(clauses5 n q.1.1 q.1.2).positive.2.1, raises_no_trace _ _ q.2.2⟩, every_change_is_a_channel n, far_end n⟩
  channels n r K hK δ hδ := by
    obtain ⟨N, E, hN, hw, h⟩ := (closing n).channels r K hK δ hδ
    exact ⟨⟨(N, E), hN, hw⟩, fun F hF a b => by rw [changed ⟨(N, E), hN, hw⟩ F hF]; exact h F hF a b⟩

/-- and the two together can always be asked -/
theorem and_both_can_be_asked (m n : ℕ) (q : Question m) (q' : Question n) : ∃ z : Question (m * n), asks z.1.1 z.1.2 = beside (asks q.1.1 q.1.2) (asks q'.1.1 q'.1.2) := both_asked q q'

end Minimal.Stages

#print axioms Minimal.Stages.closing_clauses
