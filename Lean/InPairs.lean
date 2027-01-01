/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneNumber

/-!
**With a quarter turn the outputs go in pairs, and each pair is a ring.** `it_is_the_ring` (in `OneNumber`) says that two steps turn every output over and that each step turns over just half of them. Here the pairs are made, once for all.
-/

set_option autoImplicit false

namespace Minimal.OneNumber

open Complex

variable {ι : Type} [Fintype ι] {P : ℕ → ι → Bool} {z : ℝ} {v c : ℂ}

/-- **the outputs go in pairs, and at each step every pair does the turn of a ring of two memories** -/
theorem in_pairs (two : ∀ d i, P (d + 2) i = !P d i) (half : 2 * alike (P 0) (P 1) = Fintype.card ι) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ × Bool ≃ ι), ∀ d k, (P (d + 1) (e (k, false)), P (d + 1) (e (k, true))) = Simple.turn (P d (e (k, false)), P d (e (k, true))) := by
  classical
  let S := {i // P 0 i = P 1 i}; let C := {i // ¬ P 0 i = P 1 i}
  have cS : Fintype.card S = alike (P 0) (P 1) := Fintype.card_subtype _
  have cC : Fintype.card C = Fintype.card ι - Fintype.card S := Fintype.card_subtype_compl _
  obtain ⟨m⟩ : Nonempty (S ≃ C) := ⟨Fintype.equivOfCardEq (by omega)⟩
  let f : S × Bool → ι := fun q => if (xor q.2 (decide (P 0 q.1.1 = P 0 (m q.1).1))) then (m q.1).1 else q.1.1
  have inj : Function.Injective f := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ h
    have apart : ∀ (s : S) (t : S), (m s).1 ≠ t.1 := fun s t e => (m s).2 (by rw [e]; exact t.2)
    simp only [f] at h
    split_ifs at h with h1 h2 h2
    · have q := m.injective (Subtype.ext h); subst q; refine Prod.ext rfl ?_
      revert h1 h2; cases b <;> cases b' <;> simp
    · exact absurd h (apart _ _)
    · exact absurd h.symm (apart _ _)
    · have q : k = k' := Subtype.ext h; subst q; refine Prod.ext rfl ?_
      revert h1 h2; cases b <;> cases b' <;> simp
  have card : Fintype.card (S × Bool) = Fintype.card ι := by rw [Fintype.card_prod, Fintype.card_bool]; omega
  let e : S × Bool ≃ ι := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩)
  refine ⟨S, inferInstance, e, fun d k => ?_⟩
  have start : P 1 (e (k, false)) = !P 0 (e (k, true)) ∧ P 1 (e (k, true)) = P 0 (e (k, false)) := by
    show P 1 (f (k, false)) = !P 0 (f (k, true)) ∧ P 1 (f (k, true)) = P 0 (f (k, false))
    have s1 := k.2; have s2 := (m k).2
    simp only [f]
    by_cases q : P 0 k.1 = P 0 (m k).1
    · simp only [q, decide_true, Bool.false_xor, if_true, Bool.true_xor, Bool.not_true, Bool.false_eq_true, if_false]
      revert s1 s2 q; generalize P 0 k.1 = a; generalize P 1 k.1 = a'; generalize P 0 (m k).1 = b; generalize P 1 (m k).1 = b'
      revert a a' b b'; decide
    · simp only [q, decide_false, Bool.false_xor, Bool.false_eq_true, if_false, Bool.xor_false, if_true]
      revert s1 s2 q; generalize P 0 k.1 = a; generalize P 1 k.1 = a'; generalize P 0 (m k).1 = b; generalize P 1 (m k).1 = b'
      revert a a' b b'; decide
  have all : ∀ d, P (d + 1) (e (k, false)) = !P d (e (k, true)) ∧ P (d + 1) (e (k, true)) = P d (e (k, false)) := fun d => by
    induction d with
    | zero => exact start
    | succ d ih => rw [two, two, ih.1, ih.2]; simp
  exact Prod.ext (all d).1 (all d).2

/-- so it is, whenever each place is one number, a step is `i` or `-i`, and some place is the first with every output turned over -/
theorem the_pairs [Nonempty ι] (h : Single P z v c) {e : ℕ} (over : ∀ i, P e i = !P 0 i) (q : c = I ∨ c = -I) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ × Bool ≃ ι), ∀ d k, (P (d + 1) (e (k, false)), P (d + 1) (e (k, true))) = Simple.turn (P d (e (k, false)), P d (e (k, true))) :=
  have r := it_is_the_ring h over q
  in_pairs r.1 (r.2 0)

end Minimal.OneNumber
#print axioms Minimal.OneNumber.the_pairs
