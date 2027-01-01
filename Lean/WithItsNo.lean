/-
Paper 5, Theorem 4 up to a factor. Which positive elements are answers that can be had? That no answer is negative, and that every operation followed by its
reverse is an answer, does not settle it (`StayAndSwap`). If with every answer that can be had its "no" can be had too, then every positive element can be had, up to scale.
-/
import TheTraceRule

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace PaperFive

variable {n : ℕ} {B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)}

/-- The answers that can be had, up to scale: all positive, closed under adding and scaling, with the sure one among them, enough of them that everything
that can be asked and is its own reverse is a difference of two, and with each answer its "no". -/
structure HasItsNo (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (E : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  own : ∀ e ∈ E, e ∈ B ∧ e.PosSemidef
  add : ∀ e ∈ E, ∀ f ∈ E, e + f ∈ E
  scale : ∀ e ∈ E, ∀ r : ℝ, 0 < r → r • e ∈ E
  enough : ∀ H ∈ B, Hᴴ = H → ∃ u ∈ E, ∃ v ∈ E, H = u - v
  no : ∀ e ∈ E, (1 - e).PosSemidef → 1 - e ∈ E

/-- **Theorem 4, up to a factor. Every positive element can be had.** -/
theorem every_answer {E : Set (Matrix (Fin n) (Fin n) ℂ)} (h : HasItsNo B E) : E = {e | e ∈ B ∧ e.PosSemidef} := by
  refine Set.Subset.antisymm h.own fun a ⟨aB, a0⟩ => ?_
  obtain ⟨u, hu, v, hv, e⟩ := h.enough a aB a0.1
  obtain ⟨t, ht⟩ := some_big u (h.own u hu).2.1
  have t0 := inv_pos.2 ht.1
  have no : ∀ x : Matrix (Fin n) (Fin n) ℂ, 1 - t⁻¹ • x = t⁻¹ • (t • (1 : Matrix (Fin n) (Fin n) ℂ) - x) := fun x => by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  have one : 1 - t⁻¹ • u ∈ E := h.no _ (h.scale u hu _ t0) (by rw [no]; exact scaled ht.2.2 t0.le)
  have two : 1 - t⁻¹ • a ∈ E := by
    rw [show 1 - t⁻¹ • a = (1 - t⁻¹ • u) + t⁻¹ • v by rw [e]; module]
    exact h.add _ one _ (h.scale v hv _ t0)
  have three : t⁻¹ • a ∈ E := by
    have := h.no _ two (by rw [sub_sub_cancel]; exact scaled a0 t0.le)
    rwa [sub_sub_cancel] at this
  have := h.scale _ three t ht.1
  rwa [smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul] at this

end PaperFive

#print axioms PaperFive.every_answer
