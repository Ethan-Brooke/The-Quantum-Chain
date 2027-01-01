/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneFact

/-!
**Every trial, and that there is such a world.**
1. `it_settles`: a series run by finitely many marks settles. So that part need not be put in, where trials are run so.
2. `there_is_a_world`: what `OneFact.lean` asks can be had, all together, with every series run by finitely many marks.
3. `every_trial`: however many questions have been asked, each chosen by the answers before it, each answer comes as often as its share of what is left.
4. `without_the_fact`, `the_bare_count`: what else would do, if less were asked.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Minimal

open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)

variable {n n' : ℕ} {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

/-! ## 1. Shares along a trial -/

/-- what an answer's part scores, out of what all the answers' parts score -/
noncomputable def shareOf (T : Trial n) (i : T.ι) : ℝ := self (T.left i) / ∑ j, (self (T.left j) : ℝ)

theorem self0 (H : List (Bits n)) : 0 ≤ (self H : ℝ) := by rw [self_sum]; exact div_nonneg (Finset.sum_nonneg fun _ _ => normSq_nonneg _) (by norm_num)

theorem next_self (T : Trial n) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hS : ∀ i, KeepsTheTable σ (S i) c) (i : T.ι) :
    ∑ k, (self ((T.next σ κ γ S).left ⟨i, k⟩) : ℝ) = 4 * c ^ 2 * self (T.left i) := by
  classical
  have e : ∀ k, (self ((T.next σ κ γ S).left ⟨i, k⟩) : ℝ) = ∑ r, if γ i r = k then 2 * normSq (zs (done (σ n) (S i) (T.left i)) r) else 0 := fun k => by
    rw [self_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    show normSq (zs (group (γ i) k (done (σ n) (S i) (T.left i))) r) / 2 = _
    rw [group_num]; split_ifs
    · rw [normSq_mul]; norm_num; ring
    · simp
  have t := hS i (T.left i) (T.left i)
  rw [cross_self, cross_self] at t
  have t' : (self (done (σ n) (S i) (T.left i)) : ℝ) = c * c * self (T.left i) := by exact_mod_cast t
  rw [self_sum] at t'
  simp only [e]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]; linarith

theorem next_all (T : Trial n) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hS : ∀ i, KeepsTheTable σ (S i) c) :
    ∑ p, (self ((T.next σ κ γ S).left p) : ℝ) = 4 * c ^ 2 * ∑ i, (self (T.left i) : ℝ) := by
  rw [Finset.mul_sum]
  exact (Fintype.sum_sigma fun p : (Σ i, κ i) => (self ((T.next σ κ γ S).left p) : ℝ)).trans (Finset.sum_congr rfl fun i _ => next_self σ T κ γ S c hS i)

/-- something is always left -/
theorem always_live {T : Trial n} (a : Asked σ T) : 0 < ∑ i, (self (T.left i) : ℝ) := by
  induction a with
  | start H live =>
    show 0 < ∑ _ : Unit, (self H : ℝ)
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact lt_of_le_of_ne (self0 H) (fun h => live (by exact_mod_cast h.symm))
  | next a κ γ S c hc hS ih =>
    rw [next_all σ _ κ γ S c hS]
    have : (0 : ℝ) < c := by exact_mod_cast hc
    positivity

theorem share_next {T : Trial n} (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : ∀ i, KeepsTheTable σ (S i) c) (i : T.ι) :
    ∑ k, shareOf (T.next σ κ γ S) ⟨i, k⟩ = shareOf T i := by
  have c0 : (4 * (c : ℝ) ^ 2) ≠ 0 := by have : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
                                        positivity
  simp only [shareOf]
  rw [← Finset.sum_div, next_self σ T κ γ S c hS i, next_all σ T κ γ S c hS, mul_div_mul_left _ _ c0]

open Classical in
theorem share_through {T' T : Trial n} {a' : Asked σ T'} {a : Asked σ T} {π : T'.ι → T.ι} (h : Through σ a' a π) (i : T.ι) : ∑ p with π p = i, shareOf T' p = shareOf T i := by
  induction h with
  | here a => rw [Finset.sum_filter]; simp
  | @on T' T a' a π h κ inst γ S c hc hS ih =>
    rw [← ih i, Finset.sum_filter]
    refine (Fintype.sum_sigma (fun p : (Σ i, κ i) => if π p.1 = i then shareOf (T'.next σ κ γ S) p else 0)).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : π j = i
    · simp only [if_pos hj]; exact share_next σ κ γ S c hc hS j
    · simp only [if_neg hj]; exact Finset.sum_const_zero

theorem both_read (c d : ℕ) (H G : List (Bits 1)) (h : ∀ E, (c : ℤ) * cross2 E H = d * cross2 E G) : (c : ℂ) * zs H 0 = d * zs G 0 := by
  have q : ReadsAs 1 (List.flatten (List.replicate c H)) (List.flatten (List.replicate d G)) := fun E => by
    have e : ∀ (k : ℕ) (F : List (Bits 1)), cross2 E (List.flatten (List.replicate k F)) = k * cross2 E F := fun k F => by
      have add : ∀ F G : List (Bits 1), cross2 E (F ++ G) = cross2 E F + cross2 E G := fun F G => by
        simp only [cross2, List.map_append, List.sum_append]; induction E with
        | nil => simp
        | cons x E ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      induction k with
      | zero => simp [cross2]
      | succ k ih => rw [List.replicate_succ, List.flatten_cons, add, ih]; push_cast; ring
    rw [e, e, h E]; push_cast; ring
  have f : ∀ (k : ℕ) (F : List (Bits 1)), zs (List.flatten (List.replicate k F)) 0 = k * zs F 0 := fun k F => by
    induction k with
    | zero => simp [zs]
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, Simple.zs_append, Pi.add_apply, ih]; push_cast; ring
  have := num_of_reads 1 _ _ q 0
  rwa [f, f, Nat.cast_one, one_mul] at this

theorem share_alike {T : Trial n} {U : Trial n'} (β : T.ι ≃ U.ι) (h : Alike T U β) (i : T.ι) : shareOf U (β i) = shareOf T i := by
  classical
  obtain ⟨e, c, d, he, hc, hd, h⟩ := h
  have num : ∀ i r, (c : ℂ) * zs (U.left (β i)) (e r) = d * zs (T.left i) r := fun i r => by
    have := both_read c d _ _ ((h i).1 r); rwa [atRing_num, atRing_num] at this
  have none : ∀ i t, (∀ r, t ≠ e r) → zs (U.left (β i)) t = 0 := fun i t ht => by
    have := both_read 1 0 (atRing t (U.left (β i))) [] fun E => by rw [(h i).2 t ht E]; simp
    rw [atRing_num] at this; simpa using this
  have c0 : (c : ℝ) ^ 2 ≠ 0 := by have : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
                                  positivity
  have d0 : (d : ℝ) ^ 2 ≠ 0 := by have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
                                  positivity
  have s : ∀ i, (self (U.left (β i)) : ℝ) = (d : ℝ) ^ 2 / (c : ℝ) ^ 2 * self (T.left i) := fun i => by
    have a : ∑ t, normSq (zs (U.left (β i)) t) = ∑ r, normSq (zs (U.left (β i)) (e r)) := by
      rw [← Finset.sum_image (f := fun t => normSq (zs (U.left (β i)) t)) (s := Finset.univ) (g := e) fun x _ y _ h => he h]
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
      rw [none i t fun r hr => ht (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩), map_zero]
    have b : ∀ r, normSq (zs (U.left (β i)) (e r)) = (d : ℝ) ^ 2 / (c : ℝ) ^ 2 * normSq (zs (T.left i) r) := fun r => by
      have := congrArg normSq (num i r); rw [normSq_mul, normSq_mul, normSq_natCast, normSq_natCast] at this
      field_simp; linarith
    rw [self_sum, self_sum, a, Finset.sum_congr rfl fun r _ => b r, ← Finset.mul_sum]; ring
  have k0 : (d : ℝ) ^ 2 / (c : ℝ) ^ 2 ≠ 0 := div_ne_zero d0 c0
  rw [shareOf, shareOf, ← Equiv.sum_comp β, Finset.sum_congr rfl fun j _ => s j, s i, ← Finset.mul_sum, mul_div_mul_left _ _ k0]

/-! ## 2. There is such a world -/

/-- of the first `M` whole numbers, those that leave `v` -/
theorem of_the_first (N v : ℕ) (hv : v < N) (M : ℕ) : ((Finset.range M).filter fun j => j % N = v).card = M / N + if v < M % N then 1 else 0 := by
  have N0 : 0 < N := by omega
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have dm := Nat.div_add_mod M N
    have lt := Nat.mod_lt M N0
    by_cases h : M % N + 1 < N
    · obtain ⟨a, b⟩ : (M + 1) / N = M / N ∧ (M + 1) % N = M % N + 1 := (Nat.div_mod_unique N0).mpr ⟨by omega, h⟩
      rw [a, b]
      by_cases q : M % N = v
      · rw [if_pos q, Finset.card_insert_of_notMem (by simp), ih, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg q, ih]; congr 1; split_ifs <;> omega
    · obtain ⟨a, b⟩ : (M + 1) / N = M / N + 1 ∧ (M + 1) % N = 0 := (Nat.div_mod_unique N0).mpr ⟨by rw [Nat.mul_add]; omega, N0⟩
      rw [a, b, if_neg (by omega : ¬ v < 0)]
      by_cases q : M % N = v
      · rw [if_pos q, Finset.card_insert_of_notMem (by simp), ih, if_neg (by omega)]
      · rw [if_neg q, ih, if_pos (by omega)]

/-- a series is **run by finitely many marks** where each trial's answer is read off a state with finitely many ways to stand, and each state comes of the one before -/
def ByMarks {ι : Type} (x : ℕ → ι) : Prop := ∃ (α : Type) (_ : Finite α) (g : α → α) (s : α) (f : α → ι), ∀ j, x j = f (g^[j] s)

/-- **It settles.** Finitely many marks come round, and so each answer has a how often -/
theorem it_settles {ι : Type} (x : ℕ → ι) (h : ByMarks x) (i : ι) : ∃ q, RateOf x i q := by
  classical
  obtain ⟨α, fin, g, s, f, hx⟩ := h
  -- it comes round
  obtain ⟨u, v, uv, e⟩ : ∃ u v : ℕ, u < v ∧ g^[u] s = g^[v] s := by
    obtain ⟨u, v, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun j : ℕ => g^[j] s
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · exact ⟨u, v, h, e⟩
    · exact ⟨v, u, h, e.symm⟩
  obtain ⟨p, rfl⟩ : ∃ p, v = u + p := ⟨v - u, by omega⟩
  have p0 : 0 < p := by omega
  have round : ∀ j, u ≤ j → x (j + p) = x j := fun j hj => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hx, hx, show u + t + p = t + (u + p) by ring, show u + t = t + u by ring, Function.iterate_add_apply g t, Function.iterate_add_apply g t u, e]
  -- the count, from one round to the next
  let c : ℕ → ℕ := fun M => ((Finset.range M).filter fun j => x j = i).card
  have cs : ∀ M, c (M + 1) = c M + if x M = i then 1 else 0 := fun M => by
    show ((Finset.range (M + 1)).filter _).card = _
    rw [Finset.range_add_one, Finset.filter_insert]; split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  have cp : ∀ t, c (u + t + p) + c u = c (u + t) + c (u + p) := fun t => by
    induction t with
    | zero => simp [add_comm]
    | succ t ih => rw [show u + (t + 1) + p = u + t + p + 1 by ring, show u + (t + 1) = u + t + 1 by ring, cs, cs, round (u + t) (by omega)]; omega
  have mono : ∀ M, c M ≤ M := fun M => (Finset.card_filter_le _ _).trans (by simp)
  let k : ℝ := (c (u + p) : ℝ) - c u
  let d : ℕ → ℝ := fun M => p * c M - k * M
  have dp : ∀ t, d (u + t + p) = d (u + t) := fun t => by
    have := cp t
    have : (c (u + t + p) : ℝ) + c u = c (u + t) + c (u + p) := by exact_mod_cast this
    show (p : ℝ) * c (u + t + p) - k * ((u + t + p : ℕ) : ℝ) = p * c (u + t) - k * ((u + t : ℕ) : ℝ)
    simp only [k]; push_cast; linear_combination (p : ℝ) * this
  -- what is over stays small
  let B : ℝ := ∑ M ∈ Finset.range (u + p), |d M|
  have small : ∀ M, |d M| ≤ B := fun M => by
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      by_cases h : M < u + p
      · exact Finset.single_le_sum (f := fun M => |d M|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr h)
      · obtain ⟨t, rfl⟩ : ∃ t, M = u + t + p := ⟨M - u - p, by omega⟩
        rw [dp]; exact ih _ (by omega)
  have pr : (0 : ℝ) < p := by exact_mod_cast p0
  refine ⟨k / p, ?_⟩
  unfold RateOf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun M : ℕ => B / p * (1 / (M : ℝ))) atTop (𝓝 0) := by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (B / p)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [eventually_gt_atTop 0] with M hM
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have t : ((c M : ℝ) / M - k / p) = d M / (p * M) := by simp only [d]; field_simp
  rw [Real.norm_eq_abs, show B / p * (1 / (M : ℝ)) = B / (p * M) by field_simp]
  have := small M
  calc |((((Finset.range M).filter fun j => x j = i).card : ℝ) / M) - k / p| = |d M| / (p * M) := by
        show |(c M : ℝ) / M - k / p| = _
        rw [t, abs_div, abs_of_pos (mul_pos pr M0)]
    _ ≤ B / (p * M) := div_le_div_of_nonneg_right this (mul_pos pr M0).le

theorem each_in_turn (N : ℕ) (hN : 0 < N) (v : Fin N) : RateOf (fun j : ℕ => (⟨j % N, Nat.mod_lt j hN⟩ : Fin N)) v (1 / N) := by
  classical
  have near : ∀ M : ℕ, 0 < M → |((((Finset.range M).filter fun j : ℕ => (⟨j % N, Nat.mod_lt j hN⟩ : Fin N) = v).card : ℝ) / M) - 1 / N| ≤ 1 / M := fun M hM => by
    have e : ((Finset.range M).filter fun j : ℕ => (⟨j % N, Nat.mod_lt j hN⟩ : Fin N) = v).card = M / N + if (v : ℕ) < M % N then 1 else 0 := by
      rw [← of_the_first N v v.2 M]; congr 1; ext j; simp [Fin.ext_iff]
    have M0 : (0 : ℝ) < M := by exact_mod_cast hM
    have N0 : (0 : ℝ) < N := by exact_mod_cast hN
    have dm : (N : ℝ) * (M / N : ℕ) + (M % N : ℕ) = M := by exact_mod_cast Nat.div_add_mod M N
    have lt : ((M % N : ℕ) : ℝ) < N := by exact_mod_cast Nat.mod_lt M hN
    have ge : (0 : ℝ) ≤ (M % N : ℕ) := Nat.cast_nonneg _
    have t : (((M / N + if (v : ℕ) < M % N then 1 else 0 : ℕ)) : ℝ) / M - 1 / N = (N * (if (v : ℕ) < M % N then 1 else 0 : ℕ) - (M % N : ℕ)) / N * (1 / M) := by
      push_cast; field_simp; rw [← dm]; ring
    rw [e, t, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / M)]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [abs_le]
    split_ifs with h
    · constructor
      · rw [le_div_iff₀ N0]; push_cast; linarith
      · rw [div_le_iff₀ N0]; push_cast; linarith
    · constructor
      · rw [le_div_iff₀ N0]; push_cast; linarith
      · rw [div_le_iff₀ N0]; push_cast; linarith
  unfold RateOf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [Real.norm_eq_abs]; convert near M hM

/-- any whole numbers can be a series' rates, out of their sum -/
theorem a_series {ι : Type} [Fintype ι] (k : ι → ℕ) (h : 0 < ∑ i, k i) : ∃ x : ℕ → ι, ByMarks x ∧ ∀ i, RateOf x i (k i / (∑ j, k j : ℕ)) := by
  classical
  have card : Fintype.card (Σ i, Fin (k i)) = ∑ i, k i := by simp
  let f : (Σ i, Fin (k i)) ≃ Fin (∑ i, k i) := Fintype.equivFinOfCardEq card
  refine ⟨fun j => (f.symm ⟨j % _, Nat.mod_lt j h⟩).1, ⟨Fin (∑ i, k i), inferInstance, fun v => ⟨(v + 1) % _, Nat.mod_lt _ h⟩, ⟨0, h⟩, fun v => (f.symm v).1, fun j => ?_⟩, fun i => ?_⟩
  · have : (fun v : Fin (∑ i, k i) => (⟨(v + 1) % _, Nat.mod_lt _ h⟩ : Fin (∑ i, k i)))^[j] ⟨0, h⟩ = ⟨j % _, Nat.mod_lt j h⟩ := by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', ih]; simp
    rw [this]
  have := rates_under (each_in_turn (∑ i, k i) h) (fun v => (f.symm v).1) i
  convert this using 1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 2
  rw [← Finset.card_map f.symm.toEmbedding, ← Fintype.card_fin (k i)]
  rw [← Finset.card_univ, ← Finset.card_map ⟨fun a : Fin (k i) => (⟨i, a⟩ : Σ i, Fin (k i)), fun a b e => by simpa using e⟩]
  congr 1; ext ⟨j, b⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_filter, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨f ⟨j, b⟩, by rw [Equiv.symm_apply_apply]; exact (Sigma.mk.inj ha).1.symm, by simp⟩
  · rintro ⟨v, hv, e⟩; rw [e] at hv; obtain rfl : j = i := hv; exact ⟨b, rfl⟩

theorem a_series_of_shares {T : Trial n} (a : Asked σ T) : ∃ x : ℕ → T.ι, ByMarks x ∧ ∀ i, RateOf x i (shareOf T i) := by
  have nn : ∀ i, 0 ≤ self (T.left i) := fun i => by exact_mod_cast self0 (T.left i)
  have cast : ∀ i, ((self (T.left i)).toNat : ℝ) = self (T.left i) := fun i => by exact_mod_cast Int.toNat_of_nonneg (nn i)
  have sum : ((∑ i, (self (T.left i)).toNat : ℕ) : ℝ) = ∑ i, (self (T.left i) : ℝ) := by push_cast; exact Finset.sum_congr rfl fun i _ => cast i
  obtain ⟨x, bm, hx⟩ := a_series (fun i => (self (T.left i)).toNat) (by have := always_live σ a; rw [← sum] at this; exact_mod_cast this)
  exact ⟨x, bm, fun i => by have := hx i; rwa [sum, cast] at this⟩

/-- **There is such a world.** What is asked can be had, all of it together, and with every series run by finitely many marks -/
theorem there_is_a_world : ∃ w : World σ, ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), ByMarks (w.comes a) ∧ ∀ i : T.ι, RateOf (w.comes a) i (shareOf T i) := by
  classical
  refine ⟨{ comes := fun a => (a_series_of_shares σ a).choose, settled := fun a i => ⟨_, (a_series_of_shares σ a).choose_spec.2 i⟩, fact := ?_ }, fun a => (a_series_of_shares σ a).choose_spec⟩
  intro n n' T' T U' U a' a b' b π π' β h h' al i q hq
  have e1 := rates_under (a_series_of_shares σ a').choose_spec.2 π i
  have e2 := rates_under (a_series_of_shares σ b').choose_spec.2 π' (β i)
  rw [share_through σ h'] at e2
  rw [share_through σ h] at e1
  rw [rate_one_value hq e1, ← share_alike β al i]; exact e2

/-- **Without the fact, no rule comes.** One answer each time, and every rate settled: the first answer on the list can come every time -/
theorem without_the_fact : ∃ comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι, (∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), ∃ q, RateOf (comes a) i q) ∧
    ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), ∃ i, RateOf (comes a) i 1 := by
  classical
  have some : ∀ {n : ℕ} {T : Trial n}, Asked σ T → Nonempty T.ι := fun {n T} a => by
    by_contra h; rw [not_nonempty_iff] at h; have := always_live σ a; simp at this
  have all : ∀ {ι : Type} (i : ι), RateOf (fun _ => i) i 1 := fun i => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.card_range, div_self (by positivity)]
  refine ⟨fun a _ => (some a).some, fun a i => ?_, fun a => ⟨_, all _⟩⟩
  by_cases h : (some a).some = i
  · exact ⟨1, by rw [← h]; exact all _⟩
  · refine ⟨0, tendsto_const_nhds.congr fun M => ?_⟩
    rw [Finset.filter_false_of_mem fun _ _ => h]; simp

/-- **What the freedom to stop asking is for.** Let every answer be asked a question with equally many answers. Then the bare count, each answer as often as the next whatever its share, is a fact in the same sense: it adds up under each answer, and it is the same for trials that are alike -/
theorem the_bare_count : (∀ {n : ℕ} (T : Trial n) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (j : ℕ), 1 ≤ j → (∀ i, Fintype.card (κ i) = j) → ∀ i, ∑ _k : κ i, (1 : ℝ) / Fintype.card (T.next σ κ γ S).ι = 1 / Fintype.card T.ι) ∧
    ∀ {n n' : ℕ} (T : Trial n) (U : Trial n') (β : T.ι ≃ U.ι), Alike T U β → (1 : ℝ) / Fintype.card T.ι = 1 / Fintype.card U.ι := by
  refine ⟨fun T κ inst γ S j hj h i => ?_, fun T U β _ => by rw [Fintype.card_congr β]⟩
  have e : Fintype.card (T.next σ κ γ S).ι = Fintype.card T.ι * j := (Fintype.card_sigma (α := κ)).trans (by rw [Finset.sum_congr rfl fun i _ => h i]; simp)
  have t0 : (Fintype.card T.ι : ℝ) ≠ 0 := by have := Fintype.card_pos_iff.mpr ⟨i⟩; positivity
  have j0 : (j : ℝ) ≠ 0 := by positivity
  rw [e, Finset.sum_const, Finset.card_univ, h, nsmul_eq_mul]; push_cast; field_simp

/-- **The next question is drawn.** To ask which group is to do two runs and merge them: one that does nothing, and one that crosses the line of every other ring twice -/
theorem it_is_runs_merged {κ : Type} (γ : Fin n → κ) (k : κ) : ∃ u : List (Step n (m n)), ∀ H : List (Bits n), group γ k H = done (σ n) [[], u] H := by
  classical
  have key : ∀ L : List (Fin n), L.Nodup → ∀ x : Bits n, steps (σ n) (L.flatMap fun r => [.inl r, .inl r]) x = fun a => if a ∈ L then turn (turn (x a)) else x a := fun L => by
    induction L with
    | nil => intro _ x; funext a; simp [steps]
    | cons r L ih =>
      intro nd x
      have := ih (List.nodup_cons.mp nd).2 (step (σ n) (.inl r) (step (σ n) (.inl r) x))
      rw [List.flatMap_cons]; simp only [steps, List.cons_append, List.nil_append, List.foldl_cons] at this ⊢
      rw [this]; funext a
      by_cases h : a = r
      · subst h; simp [(List.nodup_cons.mp nd).1, step]
      · simp [step, h]
  refine ⟨((Finset.univ.filter fun r => γ r ≠ k).toList).flatMap fun r => [.inl r, .inl r], fun H => ?_⟩
  have e : done (σ n) [[], ((Finset.univ.filter fun r => γ r ≠ k).toList).flatMap fun r => [.inl r, .inl r]] H = H.map (steps (σ n) []) ++ (H.map (steps (σ n) (((Finset.univ.filter fun r => γ r ≠ k).toList).flatMap fun r => [.inl r, .inl r])) ++ []) := rfl
  rw [e, List.append_nil, show H.map (steps (σ n) []) = H from List.map_id H, group]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [key _ (Finset.nodup_toList _)]; funext a
  by_cases h : γ a = k <;> simp [h]

/-! ## 3. Every trial -/

namespace World
variable {σ} (w : World σ)

/-- runs that carry one heap to another, as many times over as is wanted -/
theorem carry_many (hσ : Joined (σ n)) {L : Type} [Fintype L] (F G : L → List (Bits n)) (e : ∀ i, self (F i) = self (G i)) :
    ∃ (S : L → List (List (Step n (m n)))) (c : ℕ), 1 ≤ c ∧ (∀ i, KeepsTheTable σ (S i) c) ∧ ∀ i r, zs (done (σ n) (S i) (F i)) r = c * zs (G i) r := by
  classical
  choose S c hc hS hG _ using fun i => carried σ hσ (F i) (G i) (e i)
  have ms : ∀ (k : ℕ) (S : List (List (Step n (m n)))), Ms (σ n) (List.replicate k S).flatten = (k : ℂ) • Ms (σ n) S := fun k S => by
    induction k with
    | zero => simp [Ms]
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, Simple.Ms_append, ih]; push_cast; rw [add_smul, one_smul, add_comm]
  have num : ∀ (k : ℕ) (S : List (List (Step n (m n)))) H, zs (done (σ n) (List.replicate k S).flatten H) = (k : ℂ) • zs (done (σ n) S H) := fun k S H => by
    rw [Simple.done_is, Simple.done_is, ms, smul_mulVec]
  let k : L → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, c j
  have full : ∀ i, k i * c i = ∏ j, c j := fun i => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  refine ⟨fun i => (List.replicate (k i) (S i)).flatten, ∏ j, c j, Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by have := hc i; omega), fun i E H => ?_, fun i r => ?_⟩
  · have : (cross2 (done (σ n) (List.replicate (k i) (S i)).flatten E) (done (σ n) (List.replicate (k i) (S i)).flatten H) : ℝ) = (k i * k i) * cross2 (done (σ n) (S i) E) (done (σ n) (S i) H) := by
      rw [cross_is, cross_is, num, num, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_def, conj_natCast, ← mul_assoc, show (k i : ℂ) * k i = ((k i * k i : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
    have h : cross2 (done (σ n) (List.replicate (k i) (S i)).flatten E) (done (σ n) (List.replicate (k i) (S i)).flatten H) = (k i * k i) * cross2 (done (σ n) (S i) E) (done (σ n) (S i) H) := by exact_mod_cast this
    rw [h, hS i E H, ← full i]; push_cast; ring
  · rw [num, Pi.smul_apply, num_of_reads _ _ _ (hG i) r, ← full i, smul_eq_mul]; push_cast; ring

/-- the question "which answer's rings?", asked first -/
noncomputable def inWhich (H : List (Bits n)) (live : self H ≠ 0) {κ₀ : Type} [Fintype κ₀] (γ₀ : Fin n → κ₀) : Asked σ (Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ₀) (fun _ => γ₀) fun _ => [[]]) :=
  .next (.start H live) (fun _ => κ₀) (fun _ => γ₀) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ

theorem inWhich_left (H : List (Bits n)) {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] (γ₀ : Fin n → κ₀) (u : Unit) (k : κ₀) (s : Fin n) :
    zs ((Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ₀) (fun _ => γ₀) fun _ => [[]]).left ⟨u, k⟩) s = if γ₀ s = k then 2 * zs H s else 0 := by
  show zs (group γ₀ k (done (σ n) [[]] H)) s = _; rw [group_num, done_one]

/-- **As much room as is wanted.** Any trial has a fellow on more rings, with the same rates, and with sixteen times the score left with each answer -/
theorem room_enough (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (K : ℕ) : ∃ (M : ℕ) (U : Trial M) (b : Asked σ U) (β : T.ι ≃ U.ι), K ≤ M ∧ 0 < M ∧ ∀ i, w.often a i = w.often b (β i) ∧ self (U.left (β i)) = 16 * self (T.left i) := by
  classical
  have live := always_live σ a
  have ne : Nonempty T.ι := by by_contra h; rw [not_nonempty_iff] at h; simp at live
  -- the answers' parts laid out side by side, each in rings of its own
  let L := Fintype.card T.ι
  let f : T.ι ≃ Fin L := Fintype.equivFin T.ι
  have L0 : 0 < L := Fintype.card_pos
  let R := n + (K + 1)
  let φ : Fin L × Fin R ≃ Fin (L * R) := finProdFinEquiv
  choose g hg using fun (j : T.ι) => whole (T.left j)
  let g' : T.ι → Fin R → GaussianInt := fun j r => if h : (r : ℕ) < n then g j ⟨r, h⟩ else 0
  let x : T.ι → Fin R → ℂ := fun j r => if h : (r : ℕ) < n then zs (T.left j) ⟨r, h⟩ else 0
  have hx : ∀ j r, x j r = g' j r := fun j r => by simp only [x, g']; split_ifs; exacts [hg _ _, by simp]
  have xsum : ∀ j, ∑ r, normSq (x j r) = 2 * self (T.left j) := fun j => by
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (K + 1)))) fun r _ => by simp [x], add_zero, self_sum]
    simp [x]; ring
  let G : List (Bits (L * R)) := heap fun t => g' (f.symm (φ.symm t).1) (φ.symm t).2
  have G_num : ∀ j r, zs G (φ (f j, r)) = 2 * x j r := fun j r => by rw [heap_num, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hx]
  have tot : (self G : ℝ) = 4 * ∑ j, (self (T.left j) : ℝ) := by
    rw [self_sum, ← Equiv.sum_comp φ, Fintype.sum_prod_type, ← Equiv.sum_comp f, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G_num, normSq_mul]; rw [← Finset.mul_sum, xsum]; norm_num; ring
  have liveG : self G ≠ 0 := fun h => by rw [h, Int.cast_zero] at tot; linarith
  -- ask first "in whose rings?"
  let γ₀ : Fin (L * R) → T.ι := fun t => f.symm (φ.symm t).1
  let U0 := Trial.next σ ⟨Unit, inferInstance, fun _ => G⟩ (fun _ => T.ι) (fun _ => γ₀) fun _ => [[]]
  let b0 : Asked σ U0 := inWhich (σ := σ) G liveG γ₀
  have U0_num : ∀ (p : U0.ι) j r, zs (U0.left p) (φ (f j, r)) = if j = p.2 then 4 * x j r else 0 := fun p j r => by
    refine (inWhich_left (σ := σ) G γ₀ p.1 p.2 _).trans ?_
    rw [show γ₀ (φ (f j, r)) = j by simp [γ₀], G_num]; split_ifs <;> ring
  have U0_self : ∀ p : U0.ι, (self (U0.left p) : ℝ) = 16 * self (T.left p.2) := fun p => by
    rw [self_sum, ← Equiv.sum_comp φ, Fintype.sum_prod_type, ← Equiv.sum_comp f, Finset.sum_eq_single p.2 (fun j _ hj => Finset.sum_eq_zero fun r _ => by rw [U0_num, if_neg hj, map_zero]) (by simp),
      Finset.sum_congr rfl fun r _ => by rw [U0_num, if_pos rfl, normSq_mul], ← Finset.mul_sum, xsum]; norm_num; ring
  let β0 : T.ι ≃ U0.ι := ⟨fun j => ⟨(), j⟩, fun p => p.2, fun _ => rfl, fun _ => rfl⟩
  refine ⟨L * R, U0, b0, β0, ?_, by positivity, fun i => ⟨?_, by exact_mod_cast U0_self ⟨(), i⟩⟩⟩
  · calc K ≤ R := by omega
      _ ≤ L * R := Nat.le_mul_of_pos_left _ L0
  -- then carry what is left with each answer to the same rings: nothing tells that from the trial we have
  let J : U0.ι → List (Bits (L * R)) := fun p => heap fun t => if (φ.symm t).1 = ⟨0, L0⟩ then 2 * g' p.2 (φ.symm t).2 else 0
  have J_num : ∀ (p : U0.ι) l r, zs (J p) (φ (l, r)) = if l = ⟨0, L0⟩ then 4 * x p.2 r else 0 := fun p l r => by
    show zs (heap _) _ = _
    rw [heap_num, Equiv.symm_apply_apply]; split_ifs
    · rw [hx, map_mul, map_ofNat]; ring
    · simp
  have same : ∀ p : U0.ι, self (U0.left p) = self (J p) := fun p => by
    have : (self (U0.left p) : ℝ) = self (J p) := by
      rw [self_sum, self_sum, ← Equiv.sum_comp φ, ← Equiv.sum_comp φ (fun t => normSq (zs (J p) t)), Fintype.sum_prod_type, Fintype.sum_prod_type, ← Equiv.sum_comp f,
        Finset.sum_eq_single p.2 (fun j _ hj => Finset.sum_eq_zero fun r _ => by rw [U0_num, if_neg hj, map_zero]) (by simp),
        Finset.sum_eq_single (⟨0, L0⟩ : Fin L) (fun l _ hl => Finset.sum_eq_zero fun r _ => by rw [J_num, if_neg hl, map_zero]) (by simp)]
      congr 1; exact Finset.sum_congr rfl fun r _ => by rw [U0_num, J_num, if_pos rfl, if_pos rfl]
    exact_mod_cast this
  obtain ⟨S, c, hc, hS, hJ⟩ := carry_many (hσ (L * R)) U0.left J same
  let b : Asked σ (U0.next σ (fun _ => Unit) (fun _ _ => ()) S) := .next b0 (fun _ => Unit) (fun _ _ => ()) S c hc hS
  let β : T.ι ≃ (Σ _ : U0.ι, Unit) := ⟨fun j => ⟨⟨(), j⟩, ()⟩, fun p => p.1.2, fun _ => rfl, fun _ => rfl⟩
  have num : ∀ (j : T.ι) l r, zs ((U0.next σ (fun _ => Unit) (fun _ _ => ()) S).left (β j)) (φ (l, r)) = 2 * (c * if l = ⟨0, L0⟩ then 4 * x j r else 0) := fun j l r => by
    show zs (group (fun _ => ()) () (done (σ (L * R)) (S ⟨(), j⟩) (U0.left ⟨(), j⟩))) (φ (l, r)) = _
    rw [group_num, if_pos rfl]; exact congrArg (2 * ·) ((hJ ⟨(), j⟩ _).trans (congrArg ((c : ℂ) * ·) (J_num ⟨(), j⟩ l r)))
  have A : Alike T (U0.next σ (fun _ => Unit) (fun _ _ => ()) S) β := by
    refine alike_of_num T (U0.next σ (fun _ => Unit) (fun _ _ => ()) S) β (fun r => φ (⟨0, L0⟩, Fin.castAdd (K + 1) r)) (fun r s h => Fin.castAdd_injective _ _ (Prod.mk.inj (φ.injective h)).2) 1 (8 * c) le_rfl (by omega) (fun j r => ?_) fun j t ht => ?_
    · refine (congrArg (((1 : ℕ) : ℂ) * ·) (num j _ _)).trans ?_
      show ((1 : ℕ) : ℂ) * _ = _
      rw [if_pos rfl, show x j (Fin.castAdd (K + 1) r) = zs (T.left j) r by simp [x]]; push_cast; ring
    · obtain ⟨⟨l, r⟩, rfl⟩ := φ.surjective t
      refine (num j l r).trans ?_
      by_cases hl : l = ⟨0, L0⟩
      · have : ¬ (r : ℕ) < n := fun h => ht ⟨r, h⟩ (by rw [hl]; congr)
        rw [if_pos hl, show x j r = 0 by simp [x, this]]; ring
      · rw [if_neg hl]; ring
  exact (w.often_alike a b β A i).trans (w.goes_on b0 (fun _ => Unit) (fun _ _ => ()) S c hc hS ⟨(), i⟩ () fun k' hk => absurd rfl hk)

/-- **Even them out, and count.** Let each answer leave so many eights of score, and let there be a ring for each. Spread what the answer leaves over that many rings, the same on each, and ask which. Then carry it to the first ring. Now every answer that leaves anything leaves the very same thing, so each comes as often as the next, and it only remains to count -/
theorem even_out_and_count (hσ : Joined (σ n)) {T : Trial n} (a : Asked σ T) (n0 : 0 < n) (N : T.ι → ℕ) (hN : ∀ i, self (T.left i) = 8 * N i) (room : ∀ i, N i ≤ n) (i : T.ι) : w.often a i = N i / ∑ j, (N j : ℝ) := by
  classical
  -- spread
  let J : T.ι → List (Bits n) := fun i => heap fun t => if (t : ℕ) < N i then 2 else 0
  have J_num : ∀ i t, zs (J i) t = if (t : ℕ) < N i then 4 else 0 := fun i t => by
    show zs (heap _) t = _
    rw [heap_num]; split_ifs
    · rw [map_ofNat]; norm_num
    · simp
  have same : ∀ i, self (T.left i) = self (J i) := fun i => by
    have : (self (T.left i) : ℝ) = self (J i) := by
      have e : ∀ t : Fin n, normSq (zs (J i) t) = if (t : ℕ) < N i then 16 else 0 := fun t => by rw [J_num]; split_ifs; exacts [by norm_num, map_zero _]
      have card : (Finset.univ.filter fun t : Fin n => (t : ℕ) < N i).card = N i := by
        rw [← Finset.card_map Fin.valEmbedding, show (Finset.univ.filter fun t : Fin n => (t : ℕ) < N i).map Fin.valEmbedding = Finset.range (N i) from ?_, Finset.card_range]
        ext t; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨s, hs, e⟩ => e ▸ hs, fun h => ⟨⟨t, by have := room i; omega⟩, h, rfl⟩⟩
      rw [hN, self_sum, Finset.sum_congr rfl fun t _ => e t, ← Finset.sum_filter, Finset.sum_const, card, nsmul_eq_mul]; push_cast; ring
    exact_mod_cast this
  obtain ⟨S, c, hc, hS, hJ⟩ := carry_many hσ T.left J same
  let κ : T.ι → Type := fun i => Fin (N i - 1 + 1)
  let γ : ∀ i, Fin n → κ i := fun i t => ⟨min t (N i - 1), by omega⟩
  let b : Asked σ (T.next σ κ γ S) := .next a κ γ S c hc hS
  have num : ∀ (i : T.ι) (k : κ i) t, zs ((T.next σ κ γ S).left ⟨i, k⟩) t = if (t : ℕ) = k ∧ (k : ℕ) < N i then 8 * (c : ℂ) else 0 := fun i k t => by
    show zs (group (γ i) k (done (σ n) (S i) (T.left i))) t = _
    rw [group_num, hJ, J_num]
    have hk := k.2; have ht := t.2; have hr := room i
    by_cases h1 : (t : ℕ) = k ∧ (k : ℕ) < N i
    · rw [if_pos (Fin.ext (by show min (t : ℕ) (N i - 1) = k; omega)), if_pos (by omega), if_pos h1]; ring
    · rw [if_neg h1]
      by_cases h2 : γ i t = k
      · have h2' : min (t : ℕ) (N i - 1) = k := congrArg Fin.val h2
        rw [if_pos h2, if_neg (by omega)]; ring
      · rw [if_neg h2]
  -- carry to the first ring
  let P := T.next σ κ γ S
  let F : P.ι → List (Bits n) := fun p => if (p.2 : ℕ) < N p.1 then heap (Pi.single ⟨0, n0⟩ (4 * (c : GaussianInt))) else []
  have F_num : ∀ (p : P.ι) t, zs (F p) t = if (t : ℕ) = 0 ∧ (p.2 : ℕ) < N p.1 then 8 * (c : ℂ) else 0 := fun p t => by
    show zs (if _ then _ else _) t = _
    by_cases h : (p.2 : ℕ) < N p.1
    · rw [if_pos h, heap_num]
      by_cases t0 : (t : ℕ) = 0
      · obtain rfl : t = ⟨0, n0⟩ := Fin.ext t0
        rw [Pi.single_eq_same, if_pos ⟨rfl, h⟩, map_mul, map_ofNat, map_natCast]; ring
      · rw [Pi.single_eq_of_ne (fun e => t0 (by rw [e])), if_neg fun h => t0 h.1]; simp
    · rw [if_neg h, if_neg fun h' => h h'.2]; simp [zs]
  have numP : ∀ (p : P.ι) t, zs (P.left p) t = if (t : ℕ) = p.2 ∧ (p.2 : ℕ) < N p.1 then 8 * (c : ℂ) else 0 := fun p t => num p.1 p.2 t
  have sameP : ∀ p : P.ι, self (P.left p) = self (F p) := fun p => by
    have : (self (P.left p) : ℝ) = self (F p) := by
      rw [self_sum, self_sum]; congr 1
      by_cases h : (p.2 : ℕ) < N p.1
      · have hr := room p.1
        rw [Finset.sum_eq_single (⟨p.2, by omega⟩ : Fin n) (fun t _ ht => by rw [numP, if_neg fun h' => ht (Fin.ext h'.1), map_zero]) (by simp),
          Finset.sum_eq_single (⟨0, n0⟩ : Fin n) (fun t _ ht => by rw [F_num, if_neg fun h' => ht (Fin.ext h'.1), map_zero]) (by simp),
          numP, F_num, if_pos ⟨rfl, h⟩, if_pos ⟨rfl, h⟩]
      · rw [Finset.sum_eq_zero fun t _ => by rw [numP, if_neg fun h' => h h'.2, map_zero],
          Finset.sum_eq_zero fun t _ => by rw [F_num, if_neg fun h' => h h'.2, map_zero]]
    exact_mod_cast this
  obtain ⟨S', c', hc', hS', hF⟩ := carry_many hσ P.left F sameP
  let d : Asked σ (P.next σ (fun _ => Unit) (fun _ _ => ()) S') := .next b (fun _ => Unit) (fun _ _ => ()) S' c' hc' hS'
  have last : ∀ (p : P.ι) t, zs ((P.next σ (fun _ => Unit) (fun _ _ => ()) S').left ⟨p, ()⟩) t = 2 * (c' * zs (F p) t) := fun p t => by
    show zs (group (fun _ => ()) () (done (σ n) (S' p) (P.left p))) t = _
    rw [group_num, if_pos rfl, hF]
  have db : ∀ p : P.ι, w.often d ⟨p, ()⟩ = w.often b p := fun p => w.goes_on b (fun _ => Unit) (fun _ _ => ()) S' c' hc' hS' p () fun k' hk => absurd rfl hk
  -- each comes as often as the next
  have alike : ∀ p q : P.ι, (p.2 : ℕ) < N p.1 → (q.2 : ℕ) < N q.1 → w.often b p = w.often b q := fun p q hp hq => by
    rw [← db, ← db]
    exact w.same_left d _ _ fun t => by
      refine (last p t).trans (Eq.trans ?_ (last q t).symm); rw [F_num, F_num]; simp only [hp, hq, and_true]
  have never : ∀ p : P.ι, ¬ (p.2 : ℕ) < N p.1 → w.often b p = 0 := fun p hp => w.nothing_comes b p fun t => by
    obtain ⟨i, k⟩ := p; exact (num i k t).trans (if_neg fun h => hp h.2)
  -- count
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ∀ p : P.ι, (p.2 : ℕ) < N p.1 → w.often b p = y := by
    by_cases h : ∃ q : P.ι, (q.2 : ℕ) < N q.1
    · obtain ⟨q, hq⟩ := h; exact ⟨w.often b q, fun p hp => alike p q hp hq⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ h⟩
  have each : ∀ i, w.often a i = N i * y := fun i => by
    rw [← w.often_stays a κ γ S c hc hS i]
    show ∑ k : Fin (N i - 1 + 1), w.often b ⟨i, k⟩ = _
    by_cases h : N i = 0
    · rw [show (N i : ℝ) = 0 by exact_mod_cast h, zero_mul]; exact Finset.sum_eq_zero fun k _ => never ⟨i, k⟩ (by show ¬ (k : ℕ) < N i; omega)
    · rw [Finset.sum_congr rfl fun k _ => hy ⟨i, k⟩ (by show (k : ℕ) < N i; have := k.2; omega), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show N i - 1 + 1 = N i by omega]
  have all := (w.often_one a).2
  simp only [each] at all ⊢
  rw [← Finset.sum_mul] at all
  have ne : ∑ j, (N j : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at all; exact zero_ne_one all
  rw [eq_div_iff ne, mul_assoc, mul_comm y, all, mul_one]

/-- **Every trial.** However many questions have been asked, each one chosen by the answers before it, each answer comes as often as its share: what its part scores against itself, out of what all the parts score -/
theorem every_trial (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (i : T.ι) : w.often a i = shareOf T i := by
  classical
  have nn : ∀ i, 0 ≤ self (T.left i) := fun i => by exact_mod_cast self0 (T.left i)
  have cast : ∀ i, ((self (T.left i)).toNat : ℝ) = self (T.left i) := fun i => by exact_mod_cast Int.toNat_of_nonneg (nn i)
  obtain ⟨M, U, b, β, hK, M0, h⟩ := w.room_enough hσ a (∑ j, 2 * (self (T.left j)).toNat)
  have := w.even_out_and_count (hσ M) b M0 (fun q => 2 * (self (T.left (β.symm q))).toNat)
    (fun q => by have := (h (β.symm q)).2; rw [Equiv.apply_symm_apply] at this; rw [this]; push_cast; rw [Int.toNat_of_nonneg (nn _)]; ring)
    (fun q => (Finset.single_le_sum (f := fun j => 2 * (self (T.left j)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (β.symm q))).trans hK) (β i)
  rw [(h i).1, this, ← Equiv.sum_comp β, shareOf]
  simp only [Equiv.symm_apply_apply]; push_cast; simp only [cast]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- the same, as a count: of the first `M` trials, those with answer `i`, out of `M`, comes to the share -/
theorem every_trial_counted (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (i : T.ι) : RateOf (w.comes a) i (shareOf T i) := by rw [← w.every_trial hσ a i]; exact w.often_is a i

/-- **As quantum theory says.** Do any runs that keep the table, and ask which group. Each answer is some runs merged, and it comes, trial after trial, at the rate `tr (ρ A)` -/
theorem as_quantum_theory_says (hσ : ∀ n, Joined (σ n)) (H : List (Bits n)) (live : self H ≠ 0) {κ : Type} [Fintype κ] (γ : Fin n → κ) (S : List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : KeepsTheTable σ S c) :
    ∃ E : κ → List (List (Step n (m n))), (∀ k G, group γ k (done (σ n) S G) = done (σ n) (E k) G) ∧
      ∀ k, RateOf (fun j => (w.comes (.next (.start H live) (fun _ => κ) (fun _ => γ) (fun _ => S) c hc fun _ => hS) j).2) k (ρ [H] * A (σ n) (4 * c ^ 2) [E k]).trace.re := by
  classical
  choose u hu using fun k => it_is_runs_merged σ γ k
  have two : ∀ k (G : List (Bits n)), done (σ n) [[], u k] (done (σ n) S G) = done (σ n) (S ++ S.map (· ++ u k)) G := fun k G => by
    have e : ∀ w x, steps (σ n) (w ++ u k) x = steps (σ n) (u k) (steps (σ n) w x) := fun w x => List.foldl_append
    show (done (σ n) S G).map (steps (σ n) []) ++ ((done (σ n) S G).map (steps (σ n) (u k)) ++ []) = _
    rw [List.append_nil, show (done (σ n) S G).map (steps (σ n) []) = done (σ n) S G from List.map_id _]
    simp only [done, List.flatMap_append, List.map_flatMap, List.flatMap_map, List.map_map]
    congr 1; exact congrArg (S.flatMap ·) (funext fun w => List.map_congr_left fun x _ => (e w x).symm)
  refine ⟨fun k => S ++ S.map (· ++ u k), fun k G => (hu k _).trans (two k G), fun k => ?_⟩
  let a : Asked σ _ := .next (.start H live) (fun _ => κ) (fun _ => γ) (fun _ => S) c hc fun _ => hS
  have r1 := w.every_trial_counted hσ a ⟨(), k⟩
  have v : shareOf (Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ) (fun _ => γ) fun _ => S) ⟨(), k⟩ = (ρ [H] * A (σ n) (4 * c ^ 2) [S ++ S.map (· ++ u k)]).trace.re := by
    have t := next_all σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ) (fun _ => γ) (fun _ => S) c fun _ => hS
    have t' : ∑ p, (self ((Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ) (fun _ => γ) fun _ => S).left p) : ℝ) = 4 * c ^ 2 * self H := t.trans (by congr 1; exact Fintype.sum_unique _)
    refine (congrArg ((self (group γ k (done (σ n) S H)) : ℝ) / ·) t').trans ?_
    rw [← Simple.share_is, ofReal_re, hu, two, share]; simp
  rw [← v]
  unfold RateOf at r1 ⊢
  refine r1.congr fun M => ?_
  congr 3; ext j
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun h => by rw [h], fun h => Sigma.ext rfl (heq_of_eq h)⟩

end World

end Minimal
#print axioms Minimal.there_is_a_world
#print axioms Minimal.without_the_fact
#print axioms Minimal.World.every_trial
#print axioms Minimal.World.every_trial_counted
#print axioms Minimal.it_settles
#print axioms Minimal.the_bare_count
#print axioms Minimal.it_is_runs_merged
#print axioms Minimal.World.as_quantum_theory_says
