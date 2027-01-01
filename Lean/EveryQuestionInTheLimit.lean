/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneMoreRound
import EveryQuestion

/-!
**The form of all questions, for relative frequencies in the limit.** A question is put as in `EveryQuestion.lean`: the system gets some more strips without moments, something is done without loss to all of them together, and one looks at which strip the system is found. To each strip there belongs an answer. Under the three conditions of `OneMoreRound.lean` there is a matrix for each answer such that the answer comes as often as the matrices say (`comes_as_the_matrix_says`).
-/

set_option autoImplicit false
open Filter Topology Matrix Complex
namespace Minimal.Stages.Own.Two.Traces.Needed
open Minimal.Stages.Own.Two.Often
variable {n m : ℕ} {O : Type} [DecidableEq O] [Fintype O] {W : Often.World}

theorem spare_left {x : Runs n} (hx : NotAll x) : NotAll (withSpare m x) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨Fin.castAdd m a, by rw [comesTo_spare]; simpa [spread] using ha⟩

/-- the answer in each repetition: the one that belongs to the strip at which the system is found -/
def answers (W : Often.World) (A : Asking n m O) (x : Runs n) (hx : NotAll x) (j : ℕ) : O :=
  A.answer (W.found _ (still_there A.lossless (spare_left (m := m) hx)) j)

/-- **Every question of this kind has the form of quantum theory,** in the limit. -/
theorem comes_as_the_matrix_says (D : OneMoreRound.Round W) (E : AmongTheOthers W) (R : Room W) (A : Asking n m O) :
    ∃ (B : O → Matrix (Fin n) (Fin n) ℂ) (c : ℝ), ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      ∀ (x : Runs n) (hx : NotAll x) (o : O), Tendsto (Often.part (answers W A x hx) o) atTop
        (𝓝 ((star (fun a => comesTo (x a)) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ fun a => comesTo (x a)).re /
          ∑ o, (star (fun a => comesTo (x a)) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ fun a => comesTo (x a)).re)) := by
  obtain ⟨B, c, hc, hB⟩ := the_squares_leave_none.every_question A
  refine ⟨B, c, hc, fun x hx o => ?_⟩
  rw [← hB x hx o]
  have t := tendsto_finsetSum (Finset.univ.filter fun i => A.answer i = o) fun i _ =>
    OneMoreRound.weights D E R _ (still_there A.lossless (spare_left (m := m) hx)) i
  refine t.congr fun M => ?_
  classical
  have s := far_sum (P := fun j => answers W A x hx j = o)
    (Q := fun (i : {i // A.answer i = o}) j => W.found _ (still_there A.lossless (spare_left (m := m) hx)) j = i.1)
    (fun j => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨i, h⟩ => by show A.answer _ = o; rw [h]; exact i.2⟩)
    (fun j i i' h h' => Subtype.ext (h.symm.trans h')) M
  show _ = Often.far _ M
  rw [s, ← Finset.sum_subtype (Finset.univ.filter fun i => A.answer i = o) (by simp)
    (fun i => Often.far (fun j => W.found _ (still_there A.lossless (spare_left (m := m) hx)) j = i) M)]
  rfl

end Minimal.Stages.Own.Two.Traces.Needed
