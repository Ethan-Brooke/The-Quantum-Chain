/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import AnyOtherQuestion
import InPairsToo

/- Conditional on one fixed representation of the shares,
the only remaining rate test is on the total. No assumption on a dark answer. -/
namespace Minimal.Stages.Own.Totals
open Complex
variable {n m : ℕ} {O : Type} [Fintype O] [DecidableEq O]

noncomputable def total (ν : O → List (Place n) → ℝ) (F : List (Place n)) : ℝ :=
  ∑ o, ν o F

theorem fixed_scale
    (ν : O → List (Place n) → ℝ) (nn : ∀ o F, 0 ≤ ν o F)
    {q : Runs (n+m) → Fin (n+m) → ℝ} (h : NoTrace q) (four : 4 ≤ n+m)
    (A : Asking n m O)
    (same : ∀ F, comes F ≠ 0 → ∀ o, ν o F / total ν F = A.share q (atStrips F) o)
    {c : ℝ} (cal : ∀ F, total ν F = c * ∑ s, normSq (comes F s)) :
    ∃ k : ℝ, ∀ o F, ν o F = k * (A.asked.answer o).often F := by
  obtain ⟨N,N0,hN⟩ := A.in_all
  have nz : (0:ℝ) < N := by exact_mod_cast N0
  refine ⟨c / N, fun o F => ?_⟩
  by_cases van : total ν F = 0
  · have u : ν o F = 0 := le_antisymm (by
      rw [← van]
      exact Finset.single_le_sum (fun i _ => nn i F) (Finset.mem_univ o)) (nn o F)
    rw [u]
    by_cases z : comes F = 0
    · change 0 = c / N * A.weight (comes F) o
      rw [z,A.weight_zero,mul_zero]
    · obtain ⟨a,ha⟩ := Function.ne_iff.1 z
      have pos : 0 < ∑ s, normSq (comes F s) :=
        Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a, Finset.mem_univ _, normSq_pos.2 ha⟩
      have zc := (mul_eq_zero.mp ((cal F).symm.trans van)).resolve_right pos.ne'
      rw [zc,zero_div,zero_mul]
  have live : comes F ≠ 0 := by
    intro f
    apply van
    simp [cal F,f]
  have E := (same F live o).trans (h.found_as_asked four A F live o)
  have H : (∑ i, (A.asked.answer i).often F) = N * ∑ s, normSq (comes F s) := by
    have t := hN (atStrips F)
    rw [comes_at F] at t
    simp only [congrFun (comes_at F)] at t
    exact t
  rw [H,cal F] at E
  obtain ⟨a,ha⟩ := Function.ne_iff.1 live
  have pos : 0 < ∑ s, normSq (comes F s) :=
    Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a, Finset.mem_univ _, normSq_pos.2 ha⟩
  rw [cal F] at van
  have r := (div_eq_div_iff van (mul_pos nz pos).ne').mp E
  rw [div_mul_eq_mul_div,eq_div_iff nz.ne']
  apply mul_right_cancel₀ pos.ne'
  linear_combination r

theorem calibrated_pairs (ν : O → List (Place n) → ℝ) (A : Asking n m O)
    (scale : ∃ k : ℝ, ∀ o F, ν o F = k * (A.asked.answer o).often F) :
    ∀ o, InPairs (ν o) := by
  obtain ⟨k,hk⟩ := scale
  intro o a b c
  have t := (A.asked.answer o).pairs a b c
  rw [(A.asked.answer o).nothing,add_zero] at t
  simp only [hk,← mul_add, t]

theorem total_iff
    (ν : O → List (Place n) → ℝ) (nn : ∀ o F, 0 ≤ ν o F)
    (time : NoTime (total ν))
    (step : ∀ s F, total ν (oneOn s F) = total ν F)
    (swap : ∀ s t F, total ν (swapped s t F) = total ν F)
    {q : Runs (n+m) → Fin (n+m) → ℝ} (h : NoTrace q) (four : 4 ≤ n+m)
    (A : Asking n m O)
    (same : ∀ F, comes F ≠ 0 → ∀ o, ν o F / total ν F = A.share q (atStrips F) o) :
    (∀ o, InPairs (ν o)) ↔ InPairs (total ν) := by
  constructor
  · intro ans a b c
    simp only [total,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => ans o a b c
  · intro p
    obtain ⟨c,cal⟩ := in_all p time (fun F => Finset.sum_nonneg fun o _ => nn o F) step swap
    exact calibrated_pairs ν A (fixed_scale ν nn h four A same cal)

#print axioms fixed_scale
#print axioms calibrated_pairs
#print axioms total_iff
end Minimal.Stages.Own.Totals
