/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Trace

/-!
**Choices between two are enough.**
Any table of whole Gaussian numbers whose columns are at right angles, and all of one size `2 ^ k`, is made by steps, exchanges and choices between just two runs, one after another, but for a power of 2 all through. Each of the choices can be brought back.
So nothing has to be assumed of a choice between more than two.
How: a column is cleared at a time. An entry is odd where `1 + i` does not go into it. The odd ones come in twos, since the size is even. For each two of them, one choice between "leave it" and "exchange the two and take one step" makes both even, and gives every other row one factor `1 + i`. When none is odd, take out a factor. In the end one entry is left. (The column reduction is known for circuits over these numbers.)
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
variable [Movers] {n : ℕ}

local notation "𝔾" => GaussianInt

/-! ## 1. Odd and even -/

def ii : 𝔾 := ⟨0, 1⟩
/-- `1 + i` -/
def oo : 𝔾 := ⟨1, 1⟩

theorem ii_c : (ii : ℂ) = I := by simp [ii, GaussianInt.toComplex_def]
theorem norm_ii : ii.norm = 1 := by decide
theorem norm_oo : oo.norm = 2 := by decide
theorem oo_ne : oo ≠ 0 := by decide
theorem oo_is : oo = 1 + ii := by decide

theorem even_iff (z : 𝔾) : oo ∣ z ↔ Even z.norm := by
  obtain ⟨x, y⟩ := z
  constructor
  · rintro ⟨w, e⟩; rw [e, Zsqrtd.norm_mul, norm_oo]; exact ⟨w.norm, by ring⟩
  · rintro ⟨t, h⟩
    rw [Zsqrtd.norm_def] at h; simp only at h
    have : (x + y) % 2 = 0 := by
      rcases Int.even_or_odd' x with ⟨a, rfl | rfl⟩ <;> rcases Int.even_or_odd' y with ⟨b, rfl | rfl⟩ <;> ring_nf at h ⊢ <;> omega
    refine ⟨⟨(x + y) / 2, (y - x) / 2⟩, ?_⟩
    ext <;> simp [oo, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

/-- two odd ones, the second taken a step on if need be, make even ones of both kinds, twice over -/
theorem two_odd {z w : 𝔾} (hz : ¬ oo ∣ z) (hw : ¬ oo ∣ w) : ∃ e : ℕ, (∃ q, z + ii * (ii ^ e * w) = oo * (oo * q)) ∧ ∃ q, ii * z + ii ^ e * w = oo * (oo * q) := by
  have key : ∀ a b : ℤ, a % 2 = 0 → b % 2 = 0 → ∃ q : 𝔾, (⟨a, b⟩ : 𝔾) = oo * (oo * q) := fun a b ha hb => ⟨⟨b / 2, -(a / 2)⟩, by
    ext <;> simp [oo, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega⟩
  obtain ⟨x, y⟩ := z; obtain ⟨s, t⟩ := w
  have par : ∀ a b : ℤ, ¬ oo ∣ (⟨a, b⟩ : 𝔾) → (a + b) % 2 = 1 := fun a b h => by
    by_contra c
    exact h ⟨⟨(a + b) / 2, (b - a) / 2⟩, by ext <;> simp [oo, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega⟩
  have h1 := par _ _ hz; have h2 := par _ _ hw
  by_cases c : (x + t) % 2 = 0
  · refine ⟨0, ?_, ?_⟩
    · have : (⟨x, y⟩ : 𝔾) + ii * (ii ^ 0 * ⟨s, t⟩) = ⟨x - t, y + s⟩ := by ext <;> simp [ii, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rw [this]; exact key _ _ (by omega) (by omega)
    · have : ii * (⟨x, y⟩ : 𝔾) + ii ^ 0 * ⟨s, t⟩ = ⟨s - y, x + t⟩ := by ext <;> simp [ii, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rw [this]; exact key _ _ (by omega) (by omega)
  · refine ⟨1, ?_, ?_⟩
    · have : (⟨x, y⟩ : 𝔾) + ii * (ii ^ 1 * ⟨s, t⟩) = ⟨x - s, y - t⟩ := by ext <;> simp [ii, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
      rw [this]; exact key _ _ (by omega) (by omega)
    · have : ii * (⟨x, y⟩ : 𝔾) + ii ^ 1 * ⟨s, t⟩ = ⟨-y - t, x + s⟩ := by ext <;> simp [ii, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rw [this]; exact key _ _ (by omega) (by omega)

theorem of_size_one {z : 𝔾} (h : z.norm = 1) : ∃ e : ℕ, ii ^ e * z = 1 := by
  obtain ⟨x, y⟩ := z
  rw [Zsqrtd.norm_def] at h; simp only at h
  have hx : x * x ≤ 1 := by nlinarith [mul_self_nonneg y]
  have hy : y * y ≤ 1 := by nlinarith [mul_self_nonneg x]
  have x1 : -1 ≤ x := by nlinarith
  have x2 : x ≤ 1 := by nlinarith
  have y1 : -1 ≤ y := by nlinarith
  have y2 : y ≤ 1 := by nlinarith
  interval_cases x <;> interval_cases y <;> simp at h
  exacts [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]

/-! ## 2. What is made by twos -/

/-- one run, or a choice between two that can be brought back -/
def AtMostTwo (S : Merged n) : Prop := (∃ u, S = [u]) ∨ ∃ u v, S = [u, v] ∧ (mat S)ᴴ * mat S = (2 : ℂ) • 1

/-- made by such, one after another -/
def Made (A : Matrix (Fin n) (Fin n) 𝔾) : Prop := ∃ L : List (Merged n), (∀ S ∈ L, AtMostTwo S) ∧ (L.map mat).reverse.prod = A.map GaussianInt.toComplex

theorem made_one : Made (1 : Matrix (Fin n) (Fin n) 𝔾) := ⟨[], by simp, by ext i j; by_cases e : i = j <;> simp [e, Matrix.one_apply]⟩
theorem made_mul {A B : Matrix (Fin n) (Fin n) 𝔾} (a : Made A) (b : Made B) : Made (B * A) := by
  obtain ⟨L, h, e⟩ := a; obtain ⟨L', h', e'⟩ := b
  exact ⟨L ++ L', fun S hS => (List.mem_append.1 hS).elim (h S) (h' S), by rw [List.map_append, List.reverse_append, List.prod_append, e, e', Matrix.map_mul]⟩
theorem made_of (S : Merged n) (h : AtMostTwo S) {A : Matrix (Fin n) (Fin n) 𝔾} (e : mat S = A.map GaussianInt.toComplex) : Made A := ⟨[S], by simpa using h, by simpa using e⟩

/-- an exchange, as a table -/
def perm (τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) 𝔾 := of fun c d => if d = τ c then 1 else 0
theorem perm_mul (τ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) 𝔾) (c j : Fin n) : (perm τ * A) c j = A (τ c) j := by simp [perm, Matrix.mul_apply]

theorem perm_run (τ : Equiv.Perm (Fin n)) : ∃ u : Run n, mat1 u = (perm τ).map GaussianInt.toComplex := by
  have h : τ ∈ Subgroup.closure (Set.range (Movers.mv n)) := by rw [Movers.all]; exact Subgroup.mem_top τ
  have mv : ∀ j, mat1 ([.inr j] : Run n) = (perm (Movers.mv n j)).map GaussianInt.toComplex := fun j => by
    ext a b; simp [mat1, line, Simple.M1, perm]
  have mm : ∀ σ τ : Equiv.Perm (Fin n), perm (σ * τ) = perm τ * perm σ := fun σ τ => by
    ext1 a b; rw [perm_mul]; rfl
  refine Subgroup.closure_induction (p := fun τ _ => ∃ u : Run n, mat1 u = (perm τ).map GaussianInt.toComplex) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j, rfl⟩; exact ⟨_, mv j⟩
  · exact ⟨[], by rw [mat1_nil]; ext a b; by_cases e : a = b <;> simp [perm, Matrix.one_apply, e, eq_comm]⟩
  · rintro σ τ - - ⟨u, hu⟩ ⟨v, hv⟩; exact ⟨u ++ v, by rw [mat1_append, hu, hv, mm, Matrix.map_mul]⟩
  · rintro σ - ⟨u, hu⟩
    have pow : ∀ k : ℕ, ∃ v : Run n, mat1 v = (perm (σ ^ k)).map GaussianInt.toComplex := fun k => by
      induction k with
      | zero => exact ⟨[], by rw [mat1_nil]; ext a b; by_cases e : a = b <;> simp [perm, Matrix.one_apply, e, eq_comm]⟩
      | succ k ih => obtain ⟨v, hv⟩ := ih; exact ⟨v ++ u, by rw [mat1_append, hu, hv, pow_succ, mm, Matrix.map_mul]⟩
    obtain ⟨v, hv⟩ := pow (orderOf σ - 1)
    exact ⟨v, by rw [hv, show σ ^ (orderOf σ - 1) = σ⁻¹ from (inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one])).symm]⟩

theorem made_perm (τ : Equiv.Perm (Fin n)) : Made (perm τ) := by
  obtain ⟨u, hu⟩ := perm_run τ; exact made_of [u] (.inl ⟨u, rfl⟩) (by rw [mat_single, hu])

/-- `e` steps at one place -/
def stepAt (a : Fin n) (e : ℕ) : Matrix (Fin n) (Fin n) 𝔾 := diagonal fun c => if c = a then ii ^ e else 1
theorem stepAt_mul (a : Fin n) (e : ℕ) (A : Matrix (Fin n) (Fin n) 𝔾) (c j : Fin n) : (stepAt a e * A) c j = (if c = a then ii ^ e else 1) * A c j := by rw [stepAt, diagonal_mul]

theorem made_step (a : Fin n) (e : ℕ) : Made (stepAt a e) := by
  induction e with
  | zero => have : stepAt a 0 = 1 := by simp [stepAt]
            rw [this]; exact made_one
  | succ e ih =>
    have : stepAt a (e + 1) = stepAt a 1 * stepAt a e := by
      rw [stepAt, stepAt, stepAt, diagonal_mul_diagonal]; congr 1; funext c; split_ifs <;> ring
    rw [this]; refine made_mul ih (made_of [[.inl a]] (.inl ⟨_, rfl⟩) ?_)
    rw [mat_single]; ext c d
    by_cases h : c = d
    · subst h; by_cases h' : c = a <;> simp [mat1, line, Simple.M1, stepAt, h', ii_c]
    · simp [mat1, line, Simple.M1, stepAt, h]

/-- **the choice between "leave it" and "exchange the two and take one step"** -/
def pairUp (a b : Fin n) : Matrix (Fin n) (Fin n) 𝔾 := 1 + ii • perm (Equiv.swap a b)
theorem pairUp_mul (a b : Fin n) (A : Matrix (Fin n) (Fin n) 𝔾) (c j : Fin n) : (pairUp a b * A) c j = A c j + ii * A (Equiv.swap a b c) j := by
  rw [pairUp, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, perm_mul, smul_eq_mul]

theorem perm_swap_two (a b : Fin n) : perm (Equiv.swap a b) * perm (Equiv.swap a b) = 1 := by
  ext1 c d; rw [perm_mul, perm, of_apply, Equiv.swap_apply_self, Matrix.one_apply]; simp [eq_comm]
theorem perm_swap_star (a b : Fin n) : (perm (Equiv.swap a b))ᴴ = perm (Equiv.swap a b) := by
  ext1 c d
  simp only [conjTranspose_apply, perm, of_apply]
  have : c = Equiv.swap a b d ↔ d = Equiv.swap a b c := by constructor <;> (rintro h; rw [h, Equiv.swap_apply_self])
  by_cases h : d = Equiv.swap a b c
  · rw [if_pos h, if_pos (this.2 h), star_one]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

theorem star_ii : star ii = -ii := by decide
theorem ii_ii : ii * ii = -1 := by decide

theorem pairUp_right (a b : Fin n) : (pairUp a b)ᴴ * pairUp a b = (2 : 𝔾) • 1 := by
  rw [pairUp, conjTranspose_add, conjTranspose_one, conjTranspose_smul, perm_swap_star, star_ii]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, perm_swap_two, smul_add, smul_smul]
  rw [show ii * -ii = 1 by decide, neg_smul, two_smul, one_smul]; abel

theorem two_c {A : Matrix (Fin n) (Fin n) 𝔾} {c : 𝔾} (h : Aᴴ * A = c • 1) : (A.map GaussianInt.toComplex)ᴴ * A.map GaussianInt.toComplex = (c : ℂ) • 1 := by
  have s : (A.map GaussianInt.toComplex)ᴴ = Aᴴ.map GaussianInt.toComplex := by ext i j; simp [conjTranspose_apply, GaussianInt.toComplex_star]
  rw [s, ← Matrix.map_mul, h]; ext i j; by_cases e : i = j <;> simp [e, Matrix.one_apply]

theorem two_is : ((2 : 𝔾) : ℂ) = 2 := map_ofNat GaussianInt.toComplex 2

theorem made_pair (a b : Fin n) : Made (pairUp a b) := by
  obtain ⟨u, hu⟩ := perm_run (Equiv.swap a b)
  have m : mat [[], u ++ knock n] = (pairUp a b).map GaussianInt.toComplex := by
    have : mat [[], u ++ knock n] = 1 + mat1 (u ++ knock n) := by simp [mat, mat1_nil]
    rw [this, mat1_append, mat1_knock, hu]
    ext c d; by_cases e : c = d <;> simp [pairUp, e, Matrix.one_apply, ii_c]
  exact made_of _ (.inr ⟨_, _, rfl, by rw [m, two_c (pairUp_right a b), two_is]⟩) m

theorem made_oo : Made (oo • (1 : Matrix (Fin n) (Fin n) 𝔾)) := by
  have r : (oo • (1 : Matrix (Fin n) (Fin n) 𝔾))ᴴ * (oo • 1) = (2 : 𝔾) • 1 := by
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, show star oo * oo = 2 by decide]
  have m : mat [[], knock n] = (oo • (1 : Matrix (Fin n) (Fin n) 𝔾)).map GaussianInt.toComplex := by
    have : mat [[], knock n] = 1 + mat1 (knock n) := by simp [mat, mat1_nil]
    rw [this, mat1_knock]; ext c d; by_cases e : c = d <;> simp [oo_is, e, Matrix.one_apply, ii_c]
  exact made_of _ (.inr ⟨_, _, rfl, by rw [m, two_c r, two_is]⟩) m

theorem made_ii : Made (ii • (1 : Matrix (Fin n) (Fin n) 𝔾)) := made_of [knock n] (.inl ⟨_, rfl⟩) (by
  rw [mat_single, mat1_knock]; ext c d; by_cases e : c = d <;> simp [e, Matrix.one_apply, ii_c])

theorem made_smul {z : 𝔾} (hz : Made (z • (1 : Matrix (Fin n) (Fin n) 𝔾))) (k : ℕ) {A : Matrix (Fin n) (Fin n) 𝔾} (a : Made A) : Made (z ^ k • A) := by
  induction k with
  | zero => simpa using a
  | succ k ih => have := made_mul ih hz; rwa [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_succ'] at this

/-- what is made has columns at right angles, all of one size -/
theorem made_right {A : Matrix (Fin n) (Fin n) 𝔾} (h : Made A) : ∃ t : ℕ, Aᴴ * A = (2 : 𝔾) ^ t • 1 := by
  obtain ⟨L, h, e⟩ := h
  have : ∃ t : ℕ, ((L.map mat).reverse.prod)ᴴ * (L.map mat).reverse.prod = (2 : ℂ) ^ t • 1 := by
    clear e
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons S L ih =>
      obtain ⟨t, ht⟩ := ih fun S' h' => h S' (List.mem_cons_of_mem _ h')
      obtain ⟨s, hs⟩ : ∃ s : ℕ, (mat S)ᴴ * mat S = (2 : ℂ) ^ s • 1 := by
        rcases h S List.mem_cons_self with ⟨u, rfl⟩ | ⟨u, v, -, q⟩
        · exact ⟨0, by rw [mat_single, mat1_unitary, pow_zero, one_smul]⟩
        · exact ⟨1, by rw [q, pow_one]⟩
      refine ⟨t + s, ?_⟩
      simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (mat S), ht, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hs, smul_smul, pow_add]
  obtain ⟨t, ht⟩ := this
  refine ⟨t, ?_⟩
  rw [e] at ht
  have s : (A.map GaussianInt.toComplex)ᴴ = Aᴴ.map GaussianInt.toComplex := by ext i j; simp [conjTranspose_apply, GaussianInt.toComplex_star]
  rw [s, ← Matrix.map_mul] at ht
  ext1 i j
  have := congrFun (congrFun ht i) j
  apply GaussianInt.toComplex_injective
  rw [Matrix.map_apply] at this; rw [this]
  by_cases e : i = j <;> simp [e, Matrix.one_apply, two_is]

/-! ## 3. A column at a time -/

/-- the first `j` columns are cleared -/
def Clear (j k : ℕ) (A : Matrix (Fin n) (Fin n) 𝔾) : Prop := ∀ l : Fin n, (l : ℕ) < j → ∀ r, A r l = if r = l then oo ^ k else 0

theorem col_size {A : Matrix (Fin n) (Fin n) 𝔾} {c : 𝔾} (h : Aᴴ * A = c • 1) (j : Fin n) : ((∑ r, (A r j).norm : ℤ) : 𝔾) = c := by
  have := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
  rw [← this, Int.cast_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [Zsqrtd.norm_eq_mul_conj, conjTranspose_apply, mul_comm]

theorem two_int (t : ℕ) : ((2 : 𝔾) ^ t) = (((2 : ℤ) ^ t : ℤ) : 𝔾) := by push_cast; rfl

theorem clear_one (j : Fin n) : ∀ r m : ℕ, ∀ (k d : ℕ) (A : Matrix (Fin n) (Fin n) 𝔾) (w : Fin n → 𝔾), Aᴴ * A = (2 : 𝔾) ^ k • 1 → Clear j k A → (∀ c, A c j = oo ^ d * w c) → k = d + r → (∀ c < j, w c = 0) →
    (Finset.univ.filter fun c => ¬ Even (w c).norm).card = m → ∃ (G : Matrix (Fin n) (Fin n) 𝔾) (k' : ℕ), Made G ∧ (G * A)ᴴ * (G * A) = (2 : 𝔾) ^ k' • 1 ∧ Clear (j + 1) k' (G * A) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro k d A w right clear col kd above odds
  have size : ∑ c, (w c).norm = 2 ^ r := by
    have := col_size right j
    rw [two_int] at this
    have := Int.cast_injective (α := 𝔾) this
    simp only [col, Zsqrtd.norm_mul] at this
    rw [← Finset.mul_sum, kd, pow_add] at this
    have nd : ∀ d : ℕ, (oo ^ d).norm = 2 ^ d := fun d => by
      induction d with
      | zero => exact Zsqrtd.norm_one
      | succ d ih => rw [pow_succ, Zsqrtd.norm_mul, ih, norm_oo, pow_succ]
    rw [nd] at this
    exact mul_left_cancel₀ (by positivity) this
  by_cases r0 : r = 0
  · -- one entry is left
    subst r0
    rw [pow_zero] at size; rw [add_zero] at kd; subst kd
    have nn : ∀ c, 0 ≤ (w c).norm := fun c => GaussianInt.norm_nonneg _
    obtain ⟨s, hs⟩ : ∃ s, (w s).norm ≠ 0 := by
      by_contra q; push Not at q; simp [q] at size
    have split := Finset.add_sum_erase Finset.univ (fun c => (w c).norm) (Finset.mem_univ s)
    have rest0 : 0 ≤ ∑ c ∈ Finset.univ.erase s, (w c).norm := Finset.sum_nonneg fun c _ => nn c
    have one : (w s).norm = 1 := by have := nn s; omega
    have zero : ∀ c, c ≠ s → w c = 0 := fun c hc => by
      have : ∑ c ∈ Finset.univ.erase s, (w c).norm = 0 := by omega
      exact GaussianInt.norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => nn c).1 this c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩))
    have sj : j ≤ s := by by_contra q; exact hs (by rw [above s (_root_.not_le.1 q)]; exact Zsqrtd.norm_zero)
    obtain ⟨e, he⟩ := of_size_one one
    refine ⟨stepAt j e * perm (Equiv.swap j s), k, made_mul (made_perm _) (made_step _ _), ?_, ?_⟩
    · obtain ⟨t, ht⟩ := made_right (made_mul (made_perm (Equiv.swap j s)) (made_step j e))
      have t0 : (stepAt j e * perm (Equiv.swap j s))ᴴ * (stepAt j e * perm (Equiv.swap j s)) = 1 := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (stepAt j e)]
        have : (stepAt j e)ᴴ * stepAt j e = 1 := by
          rw [stepAt, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext c
          simp only [Pi.star_apply]; split_ifs
          · rw [star_pow, ← mul_pow, show star ii * ii = 1 by decide, one_pow]
          · simp
        rw [this, Matrix.one_mul, perm_swap_star, perm_swap_two]
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ A, t0, Matrix.one_mul, right]
    · intro l hl r
      rw [Matrix.mul_assoc, stepAt_mul, perm_mul]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
      · have lj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (lt_irrefl _)
        have ls : l ≠ s := fun e => by rw [e] at hl; exact absurd (Fin.lt_def.2 hl) (_root_.not_lt.2 sj)
        rw [clear l hl]
        by_cases rl : r = l
        · subst rl; rw [Equiv.swap_apply_of_ne_of_ne lj ls, if_neg lj, one_mul]
        · have : Equiv.swap j s r ≠ l := fun e => rl (by rw [← Equiv.swap_apply_of_ne_of_ne lj ls] at e; exact (Equiv.swap j s).injective e)
          rw [if_neg this, if_neg rl, mul_zero]
      · have : l = j := Fin.ext hl
        subst this
        rw [col]
        by_cases rl : r = l
        · subst rl; rw [Equiv.swap_apply_left, if_pos rfl, if_pos rfl, ← mul_assoc, mul_comm (ii ^ e), mul_assoc, he, mul_one]
        · rw [zero _ (fun e => rl ((Equiv.swap l s).injective (e.trans (Equiv.swap_apply_left l s).symm))), mul_zero, mul_zero, if_neg rl]
  · have pow_even : Even ((2 : ℤ) ^ r) := (Int.even_pow.2 ⟨even_two, r0⟩)
    by_cases none : ∀ c, Even (w c).norm
    · -- all even: take out a factor
      choose v hv using fun c => (even_iff (w c)).2 (none c)
      exact ihr (r - 1) (by omega) _ k (d + 1) A v right clear (fun c => by rw [col, hv, pow_succ, mul_assoc]) (by omega)
        (fun c hc => by have := above c hc; rw [hv] at this; exact (mul_eq_zero.1 this).resolve_left oo_ne) rfl
    · push Not at none
      obtain ⟨a, ha⟩ := none
      obtain ⟨b, ba, hb⟩ : ∃ b, b ≠ a ∧ ¬ Even (w b).norm := by
        by_contra q; push Not at q
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at size
        have : Even (∑ c ∈ Finset.univ.erase a, (w c).norm) := Finset.even_sum _ fun c hc => q c (Finset.mem_erase.1 hc).1
        rw [← size] at pow_even
        exact ha ((Int.even_add.1 pow_even).2 this)
      have ja : j ≤ a := by by_contra q; exact ha (by rw [above a (_root_.not_le.1 q), Zsqrtd.norm_zero]; exact Even.zero)
      have jb : j ≤ b := by by_contra q; exact hb (by rw [above b (_root_.not_le.1 q), Zsqrtd.norm_zero]; exact Even.zero)
      obtain ⟨e, ⟨q1, h1⟩, ⟨q2, h2⟩⟩ := two_odd (mt (even_iff _).1 ha) (mt (even_iff _).1 hb)
      let G := pairUp a b * stepAt b e
      have mG : Made G := made_mul (made_step _ _) (made_pair _ _)
      have rows : ∀ c l, (G * A) c l = (if c = b then ii ^ e else 1) * A c l + ii * ((if Equiv.swap a b c = b then ii ^ e else 1) * A (Equiv.swap a b c) l) := fun c l => by
        rw [Matrix.mul_assoc, pairUp_mul, stepAt_mul, stepAt_mul]
      have rowa : ∀ l, (G * A) a l = A a l + ii * (ii ^ e * A b l) := fun l => by rw [rows, if_neg ba.symm, one_mul, Equiv.swap_apply_left, if_pos rfl]
      have rowb : ∀ l, (G * A) b l = ii ^ e * A b l + ii * A a l := fun l => by rw [rows, if_pos rfl, Equiv.swap_apply_right, if_neg ba.symm, one_mul]
      have rowc : ∀ c l, c ≠ a → c ≠ b → (G * A) c l = oo * A c l := fun c l ca cb => by rw [rows, if_neg cb, Equiv.swap_apply_of_ne_of_ne ca cb, if_neg cb, oo_is]; ring
      have right' : (G * A)ᴴ * (G * A) = (2 : 𝔾) ^ (k + 1) • 1 := by
        have g : Gᴴ * G = (2 : 𝔾) • 1 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (pairUp a b), pairUp_right, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
          congr 1
          rw [stepAt, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext c
          simp only [Pi.star_apply]; split_ifs
          · rw [star_pow, ← mul_pow, show star ii * ii = 1 by decide, one_pow]
          · simp
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ A, g, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, right, smul_smul, pow_succ']
      have clear' : Clear j (k + 1) (G * A) := fun l hl r => by
        have al : a ≠ l := fun e => absurd (Fin.le_def.1 ja) (by rw [e]; omega)
        have bl : b ≠ l := fun e => absurd (Fin.le_def.1 jb) (by rw [e]; omega)
        by_cases ra : r = a
        · subst ra; rw [rowa, clear l hl, clear l hl, if_neg al, if_neg bl, if_neg al]; ring
        · by_cases rb : r = b
          · subst rb; rw [rowb, clear l hl, clear l hl, if_neg al, if_neg bl, if_neg bl]; ring
          · rw [rowc r l ra rb, clear l hl]; split_ifs
            · rw [pow_succ']
            · rw [mul_zero]
      let w' : Fin n → 𝔾 := fun c => if c = a then oo * q1 else if c = b then oo * q2 else w c
      have col' : ∀ c, (G * A) c j = oo ^ (d + 1) * w' c := fun c => by
        by_cases ca : c = a
        · subst ca; rw [rowa, col, col]; simp only [w', if_pos]
          linear_combination oo ^ d * h1
        · by_cases cb : c = b
          · subst cb; rw [rowb, col, col]; simp only [w', if_neg ca, if_pos]
            linear_combination oo ^ d * h2
          · rw [rowc c j ca cb, col]; simp only [w', if_neg ca, if_neg cb]; ring
      have above' : ∀ c < j, w' c = 0 := fun c hc => by
        have ca : c ≠ a := fun e => absurd ja (by rw [← e]; exact _root_.not_le.2 hc)
        have cb : c ≠ b := fun e => absurd jb (by rw [← e]; exact _root_.not_le.2 hc)
        simp only [w', if_neg ca, if_neg cb]; exact above c hc
      have fewer : (Finset.univ.filter fun c => ¬ Even (w' c).norm).card < m := by
        rw [← odds]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun e => ?_⟩)
        · rw [Finset.mem_filter] at hc ⊢
          refine ⟨hc.1, ?_⟩
          by_cases ca : c = a
          · exact absurd ((even_iff _).1 ⟨q1, by simp [w', ca]⟩) hc.2
          · by_cases cb : c = b
            · exact absurd ((even_iff _).1 ⟨q2, by simp [w', cb, ba]⟩) hc.2
            · have := hc.2; simpa only [w', if_neg ca, if_neg cb] using this
        · have : a ∈ Finset.univ.filter fun c => ¬ Even (w c).norm := by simpa using ha
          rw [← e, Finset.mem_filter] at this
          exact this.2 ((even_iff _).1 ⟨q1, by simp [w']⟩)
      obtain ⟨G', k', m', r', c'⟩ := ihm _ fewer (k + 1) (d + 1) (G * A) w' right' clear' col' (by omega) above' rfl
      exact ⟨G' * G, k', made_mul mG m', by rwa [Matrix.mul_assoc], by rwa [Matrix.mul_assoc]⟩

theorem clear_all (A : Matrix (Fin n) (Fin n) 𝔾) (k : ℕ) (h : Aᴴ * A = (2 : 𝔾) ^ k • 1) : ∀ j ≤ n, ∃ (G : Matrix (Fin n) (Fin n) 𝔾) (k' : ℕ), Made G ∧ (G * A)ᴴ * (G * A) = (2 : 𝔾) ^ k' • 1 ∧ Clear j k' (G * A) := by
  intro j; induction j with
  | zero => exact fun _ => ⟨1, k, made_one, by rwa [Matrix.one_mul], fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj; obtain ⟨G, k', m, r, c⟩ := ih (by omega)
    let J : Fin n := ⟨j, by omega⟩
    obtain ⟨G', k'', m', r', c'⟩ := clear_one J k' _ k' 0 (G * A) (fun c => (G * A) c J) r c (fun c => by simp) (by simp) (fun l hl => by
      have := congrFun (congrFun r l) J
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_lt hl), smul_zero, Finset.sum_eq_single l (fun s _ hs => by rw [conjTranspose_apply, c l hl, if_neg hs, star_zero, zero_mul]) (by simp),
        conjTranspose_apply, c l hl, if_pos rfl] at this
      exact (mul_eq_zero.1 this).resolve_left (by rw [star_pow]; exact pow_ne_zero _ (by decide))) rfl
    exact ⟨G' * G, k'', made_mul m m', by rwa [Matrix.mul_assoc], by rw [Matrix.mul_assoc]; exact c'⟩

theorem right_left {A : Matrix (Fin n) (Fin n) 𝔾} {k : ℕ} (h : Aᴴ * A = (2 : 𝔾) ^ k • 1) : A * Aᴴ = (2 : 𝔾) ^ k • 1 := by
  have two : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc := two_c h
  have s : (A.map GaussianInt.toComplex)ᴴ = Aᴴ.map GaussianInt.toComplex := by ext i j; simp [conjTranspose_apply, GaussianInt.toComplex_star]
  rw [map_pow, two_is] at hc
  have : (((2 : ℂ) ^ k)⁻¹ • (A.map GaussianInt.toComplex)ᴴ) * A.map GaussianInt.toComplex = 1 := by rw [Matrix.smul_mul, hc, smul_smul, inv_mul_cancel₀ two, one_smul]
  have := mul_eq_one_comm.1 this
  rw [Matrix.mul_smul, s, ← Matrix.map_mul] at this
  ext1 i j
  have e := congrFun (congrFun this i) j
  apply GaussianInt.toComplex_injective
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ two] at e
  rw [e]; by_cases ij : i = j <;> simp [ij, Matrix.one_apply, two_is]

/-- **Choices between two are enough.** Whole Gaussian numbers, columns at right angles and all of size `2 ^ k`: such a table is made of steps, exchanges and choices between two runs that can be brought back, but for a power of 2 -/
theorem by_twos (A : Matrix (Fin n) (Fin n) 𝔾) (k : ℕ) (h : Aᴴ * A = (2 : 𝔾) ^ k • 1) :
    ∃ (L : List (Merged n)) (t : ℕ), (∀ S ∈ L, (∃ u, S = [u]) ∨ ∃ u v, S = [u, v] ∧ (mat S)ᴴ * mat S = (2 : ℂ) • 1) ∧ (L.map mat).reverse.prod = (2 : ℂ) ^ t • A.map GaussianInt.toComplex := by
  obtain ⟨G, s, m, -, c⟩ := clear_all Aᴴ k (by rw [conjTranspose_conjTranspose]; exact right_left h) n le_rfl
  have g : G * Aᴴ = oo ^ s • 1 := by ext1 r l; rw [c l l.2 r]; by_cases e : r = l <;> simp [e, Matrix.one_apply]
  have g' : A * Gᴴ = (ii ^ 3 * oo) ^ s • 1 := by
    have := congrArg conjTranspose g
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one, star_pow, show star oo = ii ^ 3 * oo by decide] at this
  obtain ⟨t, ht⟩ := made_right m
  have : (2 : 𝔾) ^ t • A = ii ^ (3 * s) • (oo ^ s • G) := by
    calc (2 : 𝔾) ^ t • A = A * (Gᴴ * G) := by rw [ht, Matrix.mul_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, g', Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_pow, pow_mul]
  have made : Made ((2 : 𝔾) ^ t • A) := by rw [this]; exact made_smul made_ii _ (made_smul made_oo _ m)
  obtain ⟨L, hL, e⟩ := made
  exact ⟨L, t, hL, by rw [e]; ext i j; simp [two_is]⟩

end Minimal.Stages
#print axioms Minimal.Stages.by_twos
