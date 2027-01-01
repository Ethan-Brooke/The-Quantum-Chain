/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import QuestionsAndStates

/-!
# Strips with equal amounts occur equally often

Let a run have the same squared amplitude at each of its `n` strips, and let it not be zero. Then there is a finite list of
courses, and for every occupant of the foundation that performs them again and again the system is found at each strip with
the relative frequency `1 / n`. A group of strips has the relative frequency given by the number of its strips
(`equal_strips`).

Let a condition of an apparatus be indicated by `k` of the `n` strips. It then occurs with the relative frequency `k / n`.
The conditions of an apparatus occur equally often if each is indicated by the same number of strips. Two conditions that
are indicated by one strip and by two strips have the relative frequencies `1 / 3` and `2 / 3`. That a given apparatus is
described in this way is an assumption where the theorem is applied.

The theorem was stated and proved by a second session of this project.
-/

set_option autoImplicit false
open Complex Paper50 Paper50.InMarks Classical
open Minimal.Stages.Own (NotAll shares comesTo)

namespace EqualStrips

/-- **Strips with equal amounts occur equally often.** Each of the `n` strips has the relative frequency `1 / n`, and a
group of strips has the relative frequency given by its number. -/
theorem equal_strips {n : ℕ} (x : Moments n) (hx : NotAll x)
    (same : ∀ i j, normSq (comesTo (x i)) = normSq (comesTo (x j))) :
    ∃ L : List (Σ k, Course k), Fair L ∧ ∀ O : Occupant, AsWritten O →
      (∀ q ∈ L, O.Again q.2) → O.Again (whole Fin.val x) ∧
      (∀ i : Fin n, O.Comes (whole Fin.val x) i.val (1 / (n : ℝ))) ∧
      ∀ J : Fin n → Prop, FoundAmong O (whole Fin.val x) J
        (((Finset.univ.filter J).card : ℝ) / n) := by
  obtain ⟨L,f,h⟩ := every_strip x hx
  refine ⟨L,f,fun O W rep => ?_⟩
  obtain ⟨again,rates⟩ := h O W rep
  have eq (i : Fin n) : rate O (whole Fin.val x) i.val = 1 / (n : ℝ) := by
    rw [rates i]
    obtain ⟨j,hj⟩ := hx
    have v : normSq (comesTo (x j)) ≠ 0 := (normSq_pos.2 hj).ne'
    unfold shares
    rw [Finset.sum_congr rfl (fun k _ => same k j), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, same i j]
    field_simp
  refine ⟨again, fun i => ?_, fun J => ?_⟩
  · rw [← eq i]
    exact comes_rate _ _ again
  · have E := the_parts_add W x again J
    rw [Finset.sum_congr rfl (fun i _ => eq i), Finset.sum_const, nsmul_eq_mul,
        ← mul_div_assoc, mul_one] at E
    exact E

end EqualStrips
#print axioms EqualStrips.equal_strips
