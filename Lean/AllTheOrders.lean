/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MeterTrials

/-!
**Of all the orders in which the tries can come, nearly all give each answer near its share.** A count, over any number of trials. Nothing is supposed about which orders come, and no chance is spoken of.
-/

set_option autoImplicit false

namespace Minimal

open Simple (Bits turn Step step steps self)

variable {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) {n : ℕ}

/-- what is summed over all strings of `N`, squared -/
theorem over_all_strings {Ω : Type} [Fintype Ω] (g : Ω → ℝ) (h0 : ∑ a, g a = 0) (N : ℕ) : ∀ x : ℝ,
    (Fintype.card Ω : ℝ) * ∑ s : Fin N → Ω, (x + ∑ i, g (s i)) ^ 2 = (Fintype.card Ω : ℝ) ^ N * ((Fintype.card Ω : ℝ) * x ^ 2 + N * ∑ a, g a ^ 2) := by
  induction N with
  | zero => intro x; simp
  | succ N ih =>
    intro x
    rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
    have step : ∀ a : Ω, ∑ s : Fin N → Ω, (x + ∑ i, g ((Fin.consEquiv fun _ => Ω) (a, s) i)) ^ 2 = ∑ s : Fin N → Ω, ((x + g a) + ∑ i, g (s i)) ^ 2 := fun a => by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.sum_univ_succ]; simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]; ring
    simp only [step]
    rw [Finset.mul_sum]; simp only [ih]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e : ∑ a, (x + g a) ^ 2 = Fintype.card Ω * x ^ 2 + ∑ a, g a ^ 2 := by
      have : ∀ a, (x + g a) ^ 2 = x ^ 2 + (2 * x * g a + g a ^ 2) := fun a => by ring
      simp only [this]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [e]; push_cast; ring

open Classical in
/-- **Counted over all strings:** of all the strings of `N`, those in which the rate of `A` is off its part by `δ` or more are, out of all of them, no more than `p (1 - p) / (N δ²)` -/
theorem few_are_far {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) (N : ℕ) (hN : 1 ≤ N) (δ : ℝ) (hδ : 0 < δ) (p : ℝ) (hp : ((Finset.univ.filter A).card : ℝ) / Fintype.card Ω = p) :
    ((Finset.univ.filter fun s : Fin N → Ω => δ ≤ |((Finset.univ.filter fun i => A (s i)).card : ℝ) / N - p|).card : ℝ) / Fintype.card (Fin N → Ω) ≤ p * (1 - p) / (N * δ ^ 2) := by
  have c0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have card : ((Finset.univ.filter A).card : ℝ) = p * Fintype.card Ω := by rw [← hp]; field_simp
  set g : Ω → ℝ := fun a => (if A a then 1 else 0) - p with hg
  have s1 : ∑ a, (if A a then (1 : ℝ) else 0) = p * Fintype.card Ω := by rw [← card, Finset.sum_boole]
  have g0 : ∑ a, g a = 0 := by simp only [hg]; rw [Finset.sum_sub_distrib, s1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have g2 : ∑ a, g a ^ 2 = Fintype.card Ω * (p * (1 - p)) := by
    have : ∀ a, g a ^ 2 = (1 - 2 * p) * (if A a then 1 else 0) + p ^ 2 := fun a => by simp only [hg]; split_ifs <;> ring
    simp only [this]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, s1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have tot := over_all_strings g g0 N 0
  rw [g2] at tot
  have tot' : ∑ s : Fin N → Ω, (∑ i, g (s i)) ^ 2 = (Fintype.card Ω : ℝ) ^ N * (N * (p * (1 - p))) := by
    have := mul_left_cancel₀ c0.ne' (tot.trans (show _ = (Fintype.card Ω : ℝ) * ((Fintype.card Ω : ℝ) ^ N * (N * (p * (1 - p)))) by ring))
    simpa using this
  have dev : ∀ s : Fin N → Ω, ∑ i, g (s i) = N * (((Finset.univ.filter fun i => A (s i)).card : ℝ) / N - p) := fun s => by
    simp only [hg]; rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  set F := Finset.univ.filter fun s : Fin N → Ω => δ ≤ |((Finset.univ.filter fun i => A (s i)).card : ℝ) / N - p| with hF
  have low : (F.card : ℝ) * (N * δ) ^ 2 ≤ ∑ s : Fin N → Ω, (∑ i, g (s i)) ^ 2 := by
    calc (F.card : ℝ) * (N * δ) ^ 2 = ∑ _s ∈ F, ((N : ℝ) * δ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ F, (∑ i, g (s i)) ^ 2 := Finset.sum_le_sum fun s hs => by
          rw [dev, mul_pow, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sq_abs (_ - p)]; exact pow_le_pow_left₀ hδ.le (Finset.mem_filter.1 hs).2 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [tot'] at low
  have cc : (Fintype.card (Fin N → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ N := by rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [cc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (F.card : ℝ) * (N * δ ^ 2) * N ≤ p * (1 - p) * (Fintype.card Ω : ℝ) ^ N * N := by nlinarith [low]
  exact le_of_mul_le_mul_right this N0

open Classical in
/-- **The theorem.** Do one experiment `N` times. Each time, what is left tries for the answer, place by place, in some order, and the first has it (`Meter`). Take every way in which the `N` orders could come. Of them all, the part in which answer `i` came at a
rate that is off its share by `δ` or more is at most one in `4 N δ²`. It is a count of orders. That the world's order is one of the many, and not of the few, is not shown -/
theorem nearly_all_orders {T : Trial n} (a : Asked σ T) (o : Order T) (i : T.ι) (N : ℕ) (hN : 1 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ((Finset.univ.filter fun s : Fin N → Equiv.Perm (Fin (Fintype.card T.Place)) => δ ≤ |((Finset.univ.filter fun j => firstOf σ a ((s j).trans o) = i).card : ℝ) / N - shareOf T i|).card : ℝ) /
      Fintype.card (Fin N → Equiv.Perm (Fin (Fintype.card T.Place))) ≤ 1 / (4 * N * δ ^ 2) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine (few_are_far (fun π : Equiv.Perm (Fin (Fintype.card T.Place)) => firstOf σ a (π.trans o) = i) N hN δ hδ _ (out_of_all_the_orders σ a o i)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * shareOf T i - 1), mul_pos N0 (pow_pos hδ 2)]

end Minimal
#print axioms Minimal.nearly_all_orders
