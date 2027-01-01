/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Rounding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
**What accuracy takes, second part: the estimates.**
A table `K` with `Kᴴ K = 1` is multiplied by `D - s` and rounded to whole Gaussian numbers. What is missing to `D²` is a sum of `4 n²` rows, and each error is at most a number times `n √p / D`, where `p` is the number of rows of `K`.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
local notation "𝔾" => GaussianInt

/-! ## 1. Length of a list of numbers -/

section
variable {α : Type*} [Fintype α]

/-- the square root of the sum of the squares -/
noncomputable def N (f : α → ℂ) : ℝ := ‖(WithLp.toLp 2 f : EuclideanSpace ℂ α)‖

theorem N_nonneg (f : α → ℂ) : 0 ≤ N f := norm_nonneg _
theorem N_sq (f : α → ℂ) : N f ^ 2 = ∑ a, ‖f a‖ ^ 2 := by simp [N, EuclideanSpace.norm_sq_eq]
theorem N_add (f g : α → ℂ) : N (f + g) ≤ N f + N g := by
  have := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ α) (WithLp.toLp 2 g); simpa [N] using this
theorem N_smul (c : ℂ) (f : α → ℂ) : N (c • f) = ‖c‖ * N f := by
  have := norm_smul c (WithLp.toLp 2 f : EuclideanSpace ℂ α); simpa [N] using this
theorem N_sq' (f : α → ℂ) : ((N f ^ 2 : ℝ) : ℂ) = ∑ a, star (f a) * f a := by
  rw [N_sq, ofReal_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
/-- Cauchy and Schwarz -/
theorem cs (f g : α → ℂ) : ‖∑ a, star (f a) * g a‖ ≤ N f * N g := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 f : EuclideanSpace ℂ α) (WithLp.toLp 2 g)
  simpa [N, PiLp.inner_apply, mul_comm] using this

/-- two lists that are near give near answers to any question that makes no list longer -/
theorem near (T : (α → ℂ) →ₗ[ℂ] (α → ℂ)) (hT : ∀ w, N (T w) ≤ N w) (f g : α → ℂ) (t e : ℝ) (hf : N f ≤ t) (hg : N g ≤ t) (he : N (f - g) ≤ e) :
    ‖(∑ a, star (f a) * T f a) - ∑ a, star (g a) * T g a‖ ≤ 2 * e * t := by
  have h : (∑ a, star (f a) * T f a) - ∑ a, star (g a) * T g a = (∑ a, star ((f - g) a) * T f a) + ∑ a, star (g a) * T (f - g) a := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sub]; simp only [Pi.sub_apply, star_sub]; ring
  have e0 := (N_nonneg (f - g)).trans he
  have t0 := (N_nonneg f).trans hf
  calc _ = _ := by rw [h]
    _ ≤ _ := norm_add_le _ _
    _ ≤ N (f - g) * N (T f) + N g * N (T (f - g)) := add_le_add (cs _ _) (cs _ _)
    _ ≤ e * t + t * e := add_le_add (mul_le_mul he ((hT f).trans hf) (N_nonneg _) e0) (mul_le_mul hg ((hT _).trans he) (N_nonneg _) t0)
    _ = _ := by ring
end

/-! ## 2. Tables with many rows -/

section
variable {n : ℕ} {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

/-- a table acts on a list that may belong in part to something else -/
def onto (X : Matrix α (Fin n) ℂ) (v : Fin n × κ → ℂ) : α × κ → ℂ := fun p => ∑ b, X p.1 b * v (b, p.2)

theorem onto_add (X Y : Matrix α (Fin n) ℂ) (v : Fin n × κ → ℂ) : onto (X + Y) v = onto X v + onto Y v := by
  funext p; simp [onto, add_mul, Finset.sum_add_distrib]
theorem onto_smul (c : ℂ) (X : Matrix α (Fin n) ℂ) (v : Fin n × κ → ℂ) : onto (c • X) v = c • onto X v := by
  funext p; simp [onto, Finset.mul_sum, mul_assoc]

theorem N_onto (X : Matrix α (Fin n) ℂ) (v : Fin n × κ → ℂ) : ((N (onto X v) ^ 2 : ℝ) : ℂ) = ∑ k, ∑ a, ∑ b, star (v (a, k)) * (Xᴴ * X) a b * v (b, k) := by
  rw [N_sq', Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [onto, star_sum, Finset.sum_mul_sum, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, star_mul']
  refine Eq.trans (Finset.sum_congr rfl fun r _ => Finset.sum_comm) ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- two tables that together keep every length up to `c` -/
theorem N_two (X : Matrix α (Fin n) ℂ) (Y : Matrix β (Fin n) ℂ) (c : ℝ) (h : Xᴴ * X + Yᴴ * Y = (c : ℂ) • 1) (v : Fin n × κ → ℂ) : N (onto X v) ^ 2 + N (onto Y v) ^ 2 = c * N v ^ 2 := by
  have e : ((N (onto X v) ^ 2 + N (onto Y v) ^ 2 : ℝ) : ℂ) = ((c * N v ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_add, N_onto, N_onto, ofReal_mul, N_sq', Fintype.sum_prod_type_right, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
    · rw [← add_mul, ← mul_add, ← Matrix.add_apply, h]; simp; ring
    · intro b _ hb; rw [← add_mul, ← mul_add, ← Matrix.add_apply, h]; simp [Ne.symm hb]
    · simp
  exact_mod_cast e

theorem N_one (X : Matrix α (Fin n) ℂ) (h : Xᴴ * X = 1) (v : Fin n × κ → ℂ) : N (onto X v) = N v := by
  have := N_two X (0 : Matrix (Fin 0) (Fin n) ℂ) 1 (by simp [h]) v
  have z : N (onto (0 : Matrix (Fin 0) (Fin n) ℂ) v) ^ 2 = 0 := by rw [N_sq]; simp [onto]
  rw [z, add_zero, one_mul] at this
  exact (sq_eq_sq₀ (N_nonneg _) (N_nonneg _)).1 this

/-- a table of small numbers makes little -/
theorem N_small (R : Matrix α (Fin n) ℂ) (h : ∀ a b, ‖R a b‖ ^ 2 ≤ 1 / 2) (v : Fin n × κ → ℂ) : N (onto R v) ^ 2 ≤ (Fintype.card α * n / 2 : ℝ) * N v ^ 2 := by
  have one : ∀ p : α × κ, ‖onto R v p‖ ^ 2 ≤ (n / 2 : ℝ) * ∑ b, ‖v (b, p.2)‖ ^ 2 := fun p => by
    have a : ‖onto R v p‖ ≤ ∑ b, ‖R p.1 b‖ * ‖v (b, p.2)‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_mul_le _ _))
    have b : (∑ b, ‖R p.1 b‖ * ‖v (b, p.2)‖) ^ 2 ≤ (∑ b, ‖R p.1 b‖ ^ 2) * ∑ b, ‖v (b, p.2)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have c : ∑ b, ‖R p.1 b‖ ^ 2 ≤ (n / 2 : ℝ) := (Finset.sum_le_sum fun b _ => h p.1 b).trans (by simp; linarith)
    exact ((pow_le_pow_left₀ (norm_nonneg _) a 2).trans b).trans (mul_le_mul_of_nonneg_right c (Finset.sum_nonneg fun _ _ => by positivity))
  rw [N_sq]
  refine (Finset.sum_le_sum fun p _ => one p).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, N_sq, Fintype.sum_prod_type_right]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end

/-! ## 3. The numbers -/

/-- the step `s` is the first whole number not below `m`; three facts about it -/
theorem the_step (M : ℕ) (hM : 1 ≤ M) (m : ℝ) (m0 : 0 ≤ m) (hm : m ^ 2 = M) : m ≤ ⌈m⌉₊ ∧ 2 * (⌈m⌉₊ : ℝ) ≤ 3 * m ∧ 1 ≤ m := by
  have m1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m ^ 2 := by rw [hm]; exact_mod_cast hM
    nlinarith
  refine ⟨Nat.le_ceil m, ?_, m1⟩
  have up := Nat.ceil_lt_add_one m0
  by_cases two : 2 ≤ m
  · linarith
  · rcases Nat.lt_or_ge M 2 with h | h
    · have : M = 1 := by omega
      have e : m = 1 := by rw [this] at hm; push_cast at hm; nlinarith
      rw [e]; norm_num
    · have h2 : (2 : ℝ) ≤ m ^ 2 := by rw [hm]; exact_mod_cast h
      have c : ⌈m⌉₊ ≤ 2 := Nat.ceil_le.2 (by push_cast; linarith)
      have c' : (⌈m⌉₊ : ℝ) ≤ 2 := by exact_mod_cast c
      nlinarith

/-! ## 4. The rounding -/

section
variable {n : ℕ} {α : Type*} [Fintype α]

/-- the table in ordinary complex numbers -/
noncomputable def cx {β γ : Type*} (G : Matrix β γ 𝔾) : Matrix β γ ℂ := G.map GaussianInt.toComplex

theorem cx_star (z : 𝔾) : GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := by
  apply Complex.ext
  · rw [← GaussianInt.intCast_re, Complex.star_def, Complex.conj_re, ← GaussianInt.intCast_re]; simp only [Zsqrtd.re_star]
  · rw [← GaussianInt.intCast_im, Complex.star_def, Complex.conj_im, ← GaussianInt.intCast_im]; simp only [Zsqrtd.im_star]; push_cast; rfl

/-- the nearest whole Gaussian number -/
noncomputable def nearest (z : ℂ) : 𝔾 := ⟨_root_.round z.re, _root_.round z.im⟩

theorem nearest_off (z : ℂ) : ‖(GaussianInt.toComplex (nearest z)) - z‖ ^ 2 ≤ 1 / 2 := by
  have a := abs_le.1 (abs_sub_round z.re)
  have b := abs_le.1 (abs_sub_round z.im)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [nearest, sub_re, sub_im, GaussianInt.toComplex_def₂]
  nlinarith

theorem two_sides (z : ℂ) (B : ℝ) (B0 : 0 ≤ B) (h : 2 * ‖z‖ ^ 2 ≤ B ^ 2) : |z.re| + |z.im| ≤ B := by
  have e := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at e
  have a := sq_abs z.re; have b := sq_abs z.im
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (|z.re| - |z.im|)]) B0 |>.2

set_option maxHeartbeats 1600000 in
theorem rounded (hn : 1 ≤ n) (hp : 1 ≤ Fintype.card α) (K : Matrix α (Fin n) ℂ) (hK : Kᴴ * K = 1) (D : ℕ) (hD : 4 * n * (n * √(Fintype.card α)) ≤ D) :
    ∃ (G : Matrix α (Fin n) 𝔾) (L : Matrix (Fin n × Fin n × Fin 4) (Fin n) 𝔾),
      (cx G)ᴴ * cx G + (cx L)ᴴ * cx L = ((D ^ 2 : ℝ) : ℂ) • 1 ∧
      ∀ (κ : Type) [Fintype κ] (v : Fin n × κ → ℂ),
        N (onto (cx L) v) ^ 2 ≤ 9 / 2 * (n * √(Fintype.card α)) * D * N v ^ 2 ∧
        N (onto (((1 / D : ℝ) : ℂ) • cx G) v - onto K v) ≤ 9 / 4 * (n * √(Fintype.card α)) / D * N v := by
  classical
  set p : ℝ := (Fintype.card α : ℝ) with hpd
  set q : ℝ := √p with hq
  set m : ℝ := n * q with hm
  have p1 : 1 ≤ p := by rw [hpd]; exact_mod_cast hp
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q2 : q ^ 2 = p := Real.sq_sqrt (by linarith)
  have q1 : 1 ≤ q := by nlinarith
  have qm : q ≤ m := by rw [hm]; nlinarith
  have m2 : m ^ 2 = (n ^ 2 * Fintype.card α : ℕ) := by rw [hm, mul_pow, q2]; push_cast; rfl
  obtain ⟨s1, s2, m1⟩ := the_step _ (Nat.one_le_iff_ne_zero.2 (by positivity)) m (by linarith) m2
  set s : ℝ := (⌈m⌉₊ : ℝ) with hs
  have D4 : 4 * m ≤ D := by nlinarith
  have D0 : (0 : ℝ) < D := by linarith
  set u : ℝ := D - s with hu
  have u0 : 0 < u := by rw [hu]; linarith
  -- the half of `p`
  set w : ℝ := √(p / 2) with hw
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  have w2 : w ^ 2 = p / 2 := Real.sq_sqrt (by linarith)
  have wq : w ≤ 71 / 100 * q := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
  let G : Matrix α (Fin n) 𝔾 := fun a b => nearest ((u : ℂ) * K a b)
  let R : Matrix α (Fin n) ℂ := cx G - (u : ℂ) • K
  have hR : ∀ a b, ‖R a b‖ ^ 2 ≤ 1 / 2 := fun a b => nearest_off _
  have GR : cx G = (u : ℂ) • K + R := by simp [R]
  let H : Matrix (Fin n) (Fin n) 𝔾 := ((D ^ 2 : ℕ) : 𝔾) • 1 - Gᴴ * G
  have mirror : ∀ a b, H b a = star (H a b) := fun a b => by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, star_sub, star_sum, star_mul', star_star, Matrix.one_apply, smul_eq_mul]
    congr 1
    · by_cases e : a = b
      · subst e; simp
      · simp [e, Ne.symm e]
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  -- the columns
  have Kc : ∀ a b, ∑ r, star (K r a) * K r b = if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun hK a) b; rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have Nk : ∀ a, N (fun r => K r a) = 1 := fun a => by
    have h : ((N (fun r => K r a) ^ 2 : ℝ) : ℂ) = 1 := by rw [N_sq']; simpa using Kc a a
    have h' : N (fun r => K r a) ^ 2 = 1 := by exact_mod_cast h
    nlinarith [N_nonneg fun r => K r a]
  have Nr : ∀ a, N (fun r => R r a) ≤ w := fun a => by
    have h : N (fun r => R r a) ^ 2 ≤ w ^ 2 := by
      rw [N_sq, w2]; refine (Finset.sum_le_sum fun r _ => hR r a).trans (le_of_eq ?_); simp [hpd]; ring
    exact abs_le_of_sq_le_sq' h w0 |>.2
  let E : Fin n → Fin n → ℂ := fun a b => (u : ℂ) * ((∑ r, star (K r a) * R r b) + ∑ r, star (R r a) * K r b) + ∑ r, star (R r a) * R r b
  have hE : ∀ a b, ‖E a b‖ ≤ 2 * D * w := fun a b => by
    have e1 := cs (fun r => K r a) fun r => R r b
    have e2 := cs (fun r => R r a) fun r => K r b
    have e3 := cs (fun r => R r a) fun r => R r b
    rw [Nk] at e1 e2
    have ra := Nr a; have rb := Nr b
    have ra0 := N_nonneg fun r => R r a; have rb0 := N_nonneg fun r => R r b
    have t : ‖E a b‖ ≤ u * (w + w) + w * w := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (e3.trans (mul_le_mul ra rb rb0 w0)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg u0.le]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (by linarith) (by linarith))) u0.le
    have : w * w ≤ 2 * s * w := mul_le_mul_of_nonneg_right (by linarith) w0
    rw [hu] at t; nlinarith
  have Hc : ∀ a b, GaussianInt.toComplex (H a b) = (if a = b then ((D ^ 2 - u ^ 2 : ℝ) : ℂ) else 0) - E a b := fun a b => by
    have g : GaussianInt.toComplex (H a b) = (if a = b then ((D ^ 2 : ℝ) : ℂ) else 0) - ∑ r, star (cx G r a) * cx G r b := by
      simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, smul_eq_mul, map_sub, map_sum, map_mul, cx, Matrix.map_apply]
      congr 1
      · split_ifs <;> simp
      · exact Finset.sum_congr rfl fun r _ => by rw [cx_star]
    have k : ∑ r, star (cx G r a) * cx G r b = (u : ℂ) ^ 2 * (∑ r, star (K r a) * K r b) + E a b := by
      simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [GR]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    rw [g, k, Kc]; split_ifs <;> push_cast <;> ring
  have key : 2 * (n - 1) * q * D + 2 * D * w ≤ D ^ 2 - u ^ 2 := by
    have a : 4 * m ^ 2 ≤ q * D := by have := mul_le_mul_of_nonneg_left hD q0; rw [hm]; rw [hm] at this; nlinarith
    have b : s ^ 2 ≤ 9 / 4 * m ^ 2 := by nlinarith
    have c : n * q * D ≤ s * D := by rw [← hm]; exact mul_le_mul_of_nonneg_right s1 D0.le
    have d : D * w ≤ D * (71 / 100 * q) := mul_le_mul_of_nonneg_left wq D0.le
    rw [hu]; nlinarith
  have heavy : ∀ a, ∑ b ∈ Finset.univ.erase a, (|(H a b).re| + |(H a b).im|) ≤ (H a a).re := fun a => by
    have off : ∀ b ∈ Finset.univ.erase a, ((|(H a b).re| + |(H a b).im| : ℤ) : ℝ) ≤ 2 * D * q := fun b hb => by
      have ne := Ne.symm (Finset.ne_of_mem_erase hb)
      have h := Hc a b; rw [if_neg ne, zero_sub] at h
      have t := two_sides (GaussianInt.toComplex (H a b)) (2 * D * q) (by positivity) (by
        rw [h, norm_neg]; have t := pow_le_pow_left₀ (norm_nonneg _) (hE a b) 2; rw [mul_pow, w2] at t; rw [mul_pow (2 * (D : ℝ)) q, q2]; linarith)
      rw [Int.cast_add, Int.cast_abs, Int.cast_abs, GaussianInt.intCast_re, GaussianInt.intCast_im]; exact t
    have on : (D ^ 2 - u ^ 2 : ℝ) - 2 * D * w ≤ ((H a a).re : ℝ) := by
      have h := congrArg Complex.re (Hc a a); rw [if_pos rfl, sub_re, ofReal_re] at h
      have t := (Complex.re_le_norm (E a a)).trans (hE a a)
      rw [GaussianInt.intCast_re, h]; linarith
    have tot := Finset.sum_le_sum off
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn] at tot
    have fin : ((∑ b ∈ Finset.univ.erase a, (|(H a b).re| + |(H a b).im|) : ℤ) : ℝ) ≤ ((H a a).re : ℝ) := by
      rw [Int.cast_sum]; push_cast at tot ⊢; nlinarith
    exact_mod_cast fin
  obtain ⟨L, hL⟩ := in_rows H mirror heavy
  have whole : (cx G)ᴴ * cx G + (cx (Matrix.of L))ᴴ * cx (Matrix.of L) = ((D ^ 2 : ℝ) : ℂ) • 1 := by
    have h : Gᴴ * G + (Matrix.of L)ᴴ * Matrix.of L = ((D ^ 2 : ℕ) : 𝔾) • 1 := by
      have : (Matrix.of L)ᴴ * Matrix.of L = H := by ext1 x y; rw [Matrix.mul_apply]; exact hL x y
      rw [this]; simp [H]
    ext x y
    have h' := congrArg GaussianInt.toComplex (congrFun (congrFun h x) y)
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, map_add, map_sum, map_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h'
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, cx, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [← cx_star]; rw [h']; split_ifs <;> simp
  refine ⟨G, Matrix.of L, whole, fun κ _ v => ?_⟩
  have v0 := N_nonneg v
  -- the rest `R` makes little
  have small : N (onto R v) ≤ 71 / 100 * m * N v := by
    have h := N_small R hR v
    have h' : (p * n / 2 : ℝ) ≤ (71 / 100 * m) ^ 2 := by rw [hm, mul_pow, mul_pow, q2]; nlinarith
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]; exact h.trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _))
  have Kv := N_one K hK v
  have Gv : onto (cx G) v = (u : ℂ) • onto K v + onto R v := by rw [GR, onto_add, onto_smul]
  constructor
  · have t := N_two _ _ _ whole v
    have low : (u - 71 / 100 * m) * N v ≤ N (onto (cx G) v) := by
      have a := N_add (onto (cx G) v) ((-1 : ℂ) • onto R v)
      rw [N_smul, norm_neg, norm_one, one_mul, show onto (cx G) v + (-1 : ℂ) • onto R v = (u : ℂ) • onto K v by rw [Gv]; simp, N_smul, Complex.norm_real, Real.norm_of_nonneg u0.le, Kv] at a
      linarith
    have low' := pow_le_pow_left₀ (mul_nonneg (by rw [hu]; linarith) v0) low 2
    have e : N (onto (cx (Matrix.of L)) v) ^ 2 ≤ (D ^ 2 - (u - 71 / 100 * m) ^ 2) * N v ^ 2 := by rw [mul_pow] at low'; linarith
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hu]; nlinarith
  · have e : onto (((1 / D : ℝ) : ℂ) • cx G) v - onto K v = ((1 / D : ℝ) : ℂ) • (((-s : ℝ) : ℂ) • onto K v + onto R v) := by
      have d : (D : ℂ) ≠ 0 := by exact_mod_cast D0.ne'
      rw [onto_smul, Gv, hu]; funext x
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; field_simp; ring
    rw [e, N_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have a := N_add (((-s : ℝ) : ℂ) • onto K v) (onto R v)
    rw [N_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s), Kv] at a
    have b : N (((-s : ℝ) : ℂ) • onto K v + onto R v) ≤ 9 / 4 * m * N v := by nlinarith
    calc _ ≤ 1 / D * (9 / 4 * m * N v) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
end

end Minimal.Stages
#print axioms Minimal.Stages.rounded
