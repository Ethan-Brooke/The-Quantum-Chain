/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MarkedPlainly
import TheyCan

/-!
Two small statements that the article makes and that the other files leave to the reader.
1. For two occupants the measure of entanglement is four times the squared modulus of the determinant, over the square of the total (`for_two_occupants`).
2. Condition (M1) cannot be dropped: if the system is found by fourth powers and the system with its marker by squares, (M2) holds and (M1) does not (`noted_is_needed`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Share
open Simple (turn val)
/-- **for two occupants,** `C² = 4 |ψ₁₁ψ₂₂ − ψ₁₂ψ₂₁|² / ‖ψ‖⁴` -/
theorem for_two_occupants (z : Fin (2 * 2) → ℂ) : howMuch z = 4 * normSq (z (two 0 0) * z (two 1 1) - z (two 0 1) * z (two 1 0)) / size z ^ 2 := by
  unfold howMuch; congr 1; unfold off
  simp only [Fin.sum_univ_two]
  have e : ∀ u : ℂ, normSq (-u) = normSq u := fun u => normSq_neg u
  have a : z (two 0 1) * z (two 1 0) - z (two 0 0) * z (two 1 1) = -(z (two 0 0) * z (two 1 1) - z (two 0 1) * z (two 1 0)) := by ring
  have b : z (two 1 0) * z (two 0 1) - z (two 1 1) * z (two 0 0) = -(z (two 0 0) * z (two 1 1) - z (two 0 1) * z (two 1 0)) := by ring
  have c : z (two 1 1) * z (two 0 0) - z (two 1 0) * z (two 0 1) = z (two 0 0) * z (two 1 1) - z (two 0 1) * z (two 1 0) := by ring
  rw [a, b, c, e]
  simp only [mul_comm, sub_self, map_zero]; ring
end Minimal.Stages.Own.Two.Share

namespace Minimal.Stages.Own.Two.Plainly
open Simple (turn val)
open Minimal.Stages.Own.Plain
/-- strip 0 has two equal moments, strip 1 has one -/
def twoAndOne : Runs 2 := fun s => if s = 0 then [(true, true), (true, true)] else [(true, true)]
/-- **(M1) is needed:** fourth powers for the system and squares for the system with its marker satisfy (M2) and not (M1) -/
theorem noted_is_needed : ApartS (shares (n := 2 * 2)) ∧ ¬ NotedW (n := 2) (byRule fun z => normSq z ^ 2) (shares (n := 2 * 2)) := by
  refine ⟨the_squares_have_them.1, fun h => ?_⟩
  have left : NotAll twoAndOne := ⟨1, by simp [twoAndOne, comesTo, val, Complex.ext_iff]⟩
  have a := h 0 twoAndOne left
  rw [the_squares_have_both.2 0 twoAndOne] at a
  unfold shares byRule at a
  simp [twoAndOne, comesTo, val, normSq_apply, Fin.sum_univ_two] at a
  norm_num at a
end Minimal.Stages.Own.Two.Plainly
#print axioms Minimal.Stages.Own.Two.Share.for_two_occupants
#print axioms Minimal.Stages.Own.Two.Plainly.noted_is_needed
