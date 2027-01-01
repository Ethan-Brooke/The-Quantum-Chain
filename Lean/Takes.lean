/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Accuracy

/-!
**What accuracy takes, third part: the whole statement.**
Any operation given by `K 0, …, K (r-1)` with `∑ (K i)ᴴ K i = 1` is approached by `r + 4 n²` lists of runs. The number of lists does not depend on the accuracy, their lengths grow like `D`, and the error is at most `10 m / D` with `m = n √(r n)`.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
local notation "𝔾" => GaussianInt
variable {n : ℕ}

/-! ## 1. How many runs a list needs -/

/-- the size of an entry, `|x| + |y|` for `x + i y` -/
def size1 (z : 𝔾) : ℕ := z.re.natAbs + z.im.natAbs

/-- **twice a table of whole Gaussian numbers is what `2 ∑ (|x| + |y|)` runs do together** -/
theorem how_many [Movers] (G : Matrix (Fin n) (Fin n) 𝔾) : ∃ S : Merged n, mat S = (2 : ℂ) • cx G ∧ S.length = 2 * ∑ a, ∑ b, size1 (G a b) := by
  let A : AddSubmonoid (Matrix (Fin n) (Fin n) ℂ × ℕ) :=
    { carrier := {B | ∃ S : Merged n, mat S = (2 : ℂ) • B.1 ∧ S.length = 2 * B.2}
      zero_mem' := ⟨[], by simp [mat], rfl⟩
      add_mem' := by
        rintro _ _ ⟨S, h, l⟩ ⟨S', h', l'⟩
        exact ⟨S ++ S', by rw [show mat (S ++ S') = mat S + mat S' by simp [mat], h, h', Prod.fst_add, smul_add], by rw [List.length_append, l, l', Prod.snd_add, mul_add]⟩ }
  have units : ∀ (a b : Fin n) (k : ℕ), (single a b (I ^ k : ℂ), 1) ∈ A := fun a b k => by
    obtain ⟨u, τ, hτ, hu⟩ := Simple.reach (joined n) a b
    obtain ⟨v, hv⟩ := Simple.turned (Movers.mv n) fun r => if r = a then k else 0
    obtain ⟨w, hw⟩ := Simple.turned (Movers.mv n) fun r => if r = a then k else 2
    refine ⟨[u ++ v, u ++ w], ?_, rfl⟩
    rw [mat_is, Simple.Ms, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, Simple.M_append, Simple.M_append, ← Matrix.add_mul, hu, hv, hw, diagonal_add]
    change _ = (2 : ℂ) • single a b (I ^ k : ℂ)
    ext r c
    rw [diagonal_mul, Matrix.smul_apply, single_apply]
    by_cases hr : r = a
    · subst hr
      by_cases hc : b = c
      · subst hc; simp [hτ]; ring
      · simp [hτ, hc, Ne.symm hc]
    · simp [hr, Ne.symm hr]
  have entry : ∀ a b (z : 𝔾), (single a b (GaussianInt.toComplex z), size1 z) ∈ A := fun a b z => by
    have e : ((single a b (GaussianInt.toComplex z), size1 z) : Matrix (Fin n) (Fin n) ℂ × ℕ) =
        (z.re.toNat • (single a b (I ^ 0 : ℂ), 1) + (-z.re).toNat • (single a b (I ^ 2 : ℂ), 1)) + (z.im.toNat • (single a b (I ^ 1 : ℂ), 1) + (-z.im).toNat • (single a b (I ^ 3 : ℂ), 1)) := by
      have h : ∀ k : ℤ, ((k.toNat : ℕ) : ℂ) - (((-k).toNat : ℕ) : ℂ) = k := fun k => by
        rw [← Int.cast_natCast, ← Int.cast_natCast (-k).toNat, ← Int.cast_sub]; congr 1; omega
      have val : GaussianInt.toComplex z = z.re.toNat • I ^ 0 + (-z.re).toNat • I ^ 2 + (z.im.toNat • I ^ 1 + (-z.im).toNat • I ^ 3) := by
        rw [GaussianInt.toComplex_def, ← h z.re, ← h z.im]; simp [pow_succ]; ring
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_single, ← single_add]; rw [val]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, size1]; omega
    rw [e]
    exact A.add_mem (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _)) (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _))
  have all : (∑ a, ∑ b, (single a b (GaussianInt.toComplex (G a b)), size1 (G a b))) ∈ A := A.sum_mem fun a _ => A.sum_mem fun b _ => entry a b _
  obtain ⟨S, h, l⟩ := all
  refine ⟨S, ?_, ?_⟩
  · rw [h]; congr 1
    rw [Prod.fst_sum, matrix_eq_sum_single (cx G)]
    exact Finset.sum_congr rfl fun a _ => by rw [Prod.fst_sum]; rfl
  · rw [l, Prod.snd_sum]; congr 1; exact Finset.sum_congr rfl fun a _ => Prod.snd_sum

/-! ## 2. The whole statement -/

section
variable {κ : Type} [Fintype κ] {ι : Type*} [Fintype ι]

/-- the tables of a family, one below the other -/
def stack (X : ι → Matrix (Fin n) (Fin n) ℂ) : Matrix (ι × Fin n) (Fin n) ℂ := fun p b => X p.1 p.2 b

theorem stack_sq (X : ι → Matrix (Fin n) (Fin n) ℂ) : (stack X)ᴴ * stack X = ∑ i, (X i)ᴴ * X i := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, stack]
  exact Fintype.sum_prod_type _

theorem N_blocks (f : (ι × Fin n) × κ → ℂ) : N f ^ 2 = ∑ i, N (fun q : Fin n × κ => f ((i, q.1), q.2)) ^ 2 := by
  simp only [N_sq, Fintype.sum_prod_type]

/-- the same question asked of each block -/
def blocks (T : (Fin n × κ → ℂ) →ₗ[ℂ] (Fin n × κ → ℂ)) : ((ι × Fin n) × κ → ℂ) →ₗ[ℂ] ((ι × Fin n) × κ → ℂ) where
  toFun f p := T (fun q => f ((p.1.1, q.1), q.2)) (p.1.2, p.2)
  map_add' f g := by funext p; exact congrFun (map_add T (fun q => f ((p.1.1, q.1), q.2)) fun q => g ((p.1.1, q.1), q.2)) (p.1.2, p.2)
  map_smul' c f := by funext p; exact congrFun (map_smul T c fun q => f ((p.1.1, q.1), q.2)) (p.1.2, p.2)

theorem blocks_short (T : (Fin n × κ → ℂ) →ₗ[ℂ] (Fin n × κ → ℂ)) (hT : ∀ w, N (T w) ≤ N w) (f : (ι × Fin n) × κ → ℂ) : N (blocks T f) ≤ N f := by
  refine abs_le_of_sq_le_sq' ?_ (N_nonneg _) |>.2
  rw [N_blocks, N_blocks f]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (N_nonneg _) (hT fun q : Fin n × κ => f ((i, q.1), q.2)) 2
  exact h

/-- the answer to a question put to a list -/
noncomputable def ask (T : (Fin n × κ → ℂ) →ₗ[ℂ] (Fin n × κ → ℂ)) (f : Fin n × κ → ℂ) : ℂ := ∑ q, star (f q) * T f q

theorem ask_blocks (T : (Fin n × κ → ℂ) →ₗ[ℂ] (Fin n × κ → ℂ)) (X : ι → Matrix (Fin n) (Fin n) ℂ) (v : Fin n × κ → ℂ) :
    ∑ p, star (onto (stack X) v p) * blocks T (onto (stack X) v) p = ∑ i, ask T (onto (X i) v) := by
  simp only [Fintype.sum_prod_type, ask]; rfl
end

/-- **What accuracy takes.** `G` and `L` are whole; with `D²` they make up exactly 1. The lists `L` have little weight in every state; each answer has nearly its share; and the state that is left, also of a part of something larger, is nearly right for every question that makes nothing longer. -/
theorem accuracy {r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (D : ℕ) (hD : 4 * n * (n * √(r * n)) ≤ D) :
    ∃ (G : Fin r → Matrix (Fin n) (Fin n) 𝔾) (L : Fin n × Fin n × Fin 4 → Matrix (Fin n) (Fin n) 𝔾),
      (∑ i, (cx (G i))ᴴ * cx (G i) + ∑ j, (cx (L j))ᴴ * cx (L j) = ((D ^ 2 : ℝ) : ℂ) • 1) ∧
      ((∀ i, (2 * ∑ a, ∑ b, size1 (G i a b) : ℕ) ≤ 3 * n ^ 2 * D) ∧ ∀ j, (2 * ∑ a, ∑ b, size1 (L j a b) : ℕ) ≤ 3 * n ^ 2 * D) ∧
      ∀ (κ : Type) [Fintype κ] (v : Fin n × κ → ℂ),
        (∑ j, N (onto (cx (L j)) v) ^ 2) / D ^ 2 ≤ 6 * (n * √(r * n)) / D * N v ^ 2 ∧
        (∀ (f : Fin n × Fin n × Fin 4 → Fin r) (i : Fin r), |(N (onto (cx (G i)) v) ^ 2 + ∑ j with f j = i, N (onto (cx (L j)) v) ^ 2) / D ^ 2 - N (onto (K i) v) ^ 2| ≤ 10 * (n * √(r * n)) / D * N v ^ 2) ∧
        ∀ T : (Fin n × κ → ℂ) →ₗ[ℂ] (Fin n × κ → ℂ), (∀ w, N (T w) ≤ N w) →
          ‖((D : ℂ) ^ 2)⁻¹ * (∑ i, ask T (onto (cx (G i)) v) + ∑ j, ask T (onto (cx (L j)) v)) - ∑ i, ask T (onto (K i) v)‖ ≤ 10 * (n * √(r * n)) / D * N v ^ 2 := by
  classical
  have card : Fintype.card (Fin r × Fin n) = r * n := by simp
  obtain ⟨G', L', whole, est⟩ := rounded (α := Fin r × Fin n) hn (by rw [card]; exact Nat.mul_pos hr hn) (stack K) (by rw [stack_sq, hK]) D (by rw [card]; push_cast; exact hD)
  rw [card] at est; simp only [Nat.cast_mul] at est
  set m : ℝ := n * √(r * n) with hm
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have m1 : 1 ≤ m := by
    have : 1 ≤ √((r : ℝ) * n) := Real.one_le_sqrt.2 (by nlinarith)
    rw [hm]; nlinarith
  have D0 : (0 : ℝ) < D := by nlinarith
  let o : Fin n := ⟨0, hn⟩
  let G : Fin r → Matrix (Fin n) (Fin n) 𝔾 := fun i a b => G' (i, a) b
  let L : Fin n × Fin n × Fin 4 → Matrix (Fin n) (Fin n) 𝔾 := fun j a b => if a = o then L' j b else 0
  have sG : stack (fun i => cx (G i)) = cx G' := rfl
  have cL : ∀ j a b, cx (L j) a b = if a = o then cx L' j b else 0 := fun j a b => by
    change GaussianInt.toComplex (if a = o then L' j b else 0) = _
    split_ifs
    · rfl
    · exact map_zero _
  have one : ∑ i, (cx (G i))ᴴ * cx (G i) + ∑ j, (cx (L j))ᴴ * cx (L j) = ((D ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← whole, ← sG, stack_sq]; congr 1
    ext a b; simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, cL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single o (fun c _ hc => by simp [hc]) (by simp)]; simp
  -- an entry is not above `D`
  have small : ∀ z : 𝔾, ‖GaussianInt.toComplex z‖ ^ 2 ≤ (D : ℝ) ^ 2 → 2 * size1 z ≤ 3 * D := fun z h => by
    have a := two_sides (GaussianInt.toComplex z) (3 / 2 * D) (by positivity) (by nlinarith)
    rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at a
    have c : ∀ k : ℤ, ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := fun k => by rw [Nat.cast_natAbs, Int.cast_abs]
    have : (2 * size1 z : ℝ) ≤ 3 * D := by simp only [size1]; rw [Nat.cast_add, c, c]; linarith
    exact_mod_cast this
  have diag : ∀ b, (∑ i, ∑ a, ‖cx (G i) a b‖ ^ 2) + ∑ j, ∑ a, ‖cx (L j) a b‖ ^ 2 = (D : ℝ) ^ 2 := fun b => by
    have h := congrFun (congrFun one b) b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    have t : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [t] at h; exact_mod_cast h
  have pos : ∀ {β : Type} [Fintype β] (X : β → Matrix (Fin n) (Fin n) ℂ) (b : Fin n), 0 ≤ ∑ i, ∑ a, ‖X i a b‖ ^ 2 := fun X b => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have le1 : ∀ {β : Type} [Fintype β] (X : β → Matrix (Fin n) (Fin n) ℂ) (i : β) (a b : Fin n), ‖X i a b‖ ^ 2 ≤ ∑ i, ∑ a, ‖X i a b‖ ^ 2 := fun X i a b =>
    (Finset.single_le_sum (f := fun a => ‖X i a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun i => ∑ a, ‖X i a b‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
  have count : ∀ X : Matrix (Fin n) (Fin n) 𝔾, (∀ a b, 2 * size1 (X a b) ≤ 3 * D) → 2 * ∑ a, ∑ b, size1 (X a b) ≤ 3 * n ^ 2 * D := fun X h => by
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b).trans (le_of_eq ?_)
    simp; ring
  refine ⟨G, L, one, ⟨fun i => count _ fun a b => small _ ?_, fun j => count _ fun a b => small _ ?_⟩, fun κ _ v => ?_⟩
  · have := diag b; have h1 := le1 (fun i => cx (G i)) i a b; have h2 := pos (fun j => cx (L j)) b
    exact h1.trans (by linarith)
  · have := diag b; have h1 := le1 (fun j => cx (L j)) j a b; have h2 := pos (fun i => cx (G i)) b
    exact h1.trans (by linarith)
  obtain ⟨few, close⟩ := est κ v
  have v0 := N_nonneg v
  have NL : ∑ j, N (onto (cx (L j)) v) ^ 2 = N (onto (cx L') v) ^ 2 := by
    simp only [N_sq, Fintype.sum_prod_type (α₂ := κ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single o (fun c _ hc => by simp [onto, cL, hc]) (by simp)]
    simp [onto, cL]
  have L0 : ∀ j, 0 ≤ N (onto (cx (L j)) v) ^ 2 := fun j => sq_nonneg _
  have few' : (∑ j, N (onto (cx (L j)) v) ^ 2) / D ^ 2 ≤ 9 / 2 * m / D * N v ^ 2 := by
    rw [NL, div_le_iff₀ (by positivity)]; refine few.trans (le_of_eq ?_); field_simp
  -- the two long lists
  set x := onto (((1 / D : ℝ) : ℂ) • cx G') v with hx
  set y := onto (stack K) v with hy
  have Ny : N y = N v := N_one _ (by rw [stack_sq, hK]) v
  have Nx : N x ≤ N v := by
    have t := N_two _ _ _ whole v
    have t' : N (onto (cx G') v) ≤ D * N v := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow]; have := sq_nonneg (N (onto (cx L') v)); linarith
    rw [hx, onto_smul, N_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ D0]; exact t'
  have askx : ∀ (T : (Fin n × κ → ℂ) →ₗ[ℂ] (Fin n × κ → ℂ)) i, ask T (fun q => x ((i, q.1), q.2)) = ((D : ℂ) ^ 2)⁻¹ * ask T (onto (cx (G i)) v) := fun T i => by
    have e : (fun q : Fin n × κ => x ((i, q.1), q.2)) = ((1 / D : ℝ) : ℂ) • onto (cx (G i)) v := by rw [hx, onto_smul]; rfl
    rw [e]; simp only [ask, map_smul, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast; rw [one_div, ← inv_pow]; ring
  refine ⟨few'.trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num) (sq_nonneg _)), fun f i => ?_, fun T hT => ?_⟩
  · -- one answer
    let xi : Fin n × κ → ℂ := fun q => x ((i, q.1), q.2)
    let yi : Fin n × κ → ℂ := fun q => y ((i, q.1), q.2)
    have part : ∀ g : (Fin r × Fin n) × κ → ℂ, N (fun q : Fin n × κ => g ((i, q.1), q.2)) ≤ N g := fun g => by
      refine abs_le_of_sq_le_sq' ?_ (N_nonneg _) |>.2
      rw [N_blocks g]; exact Finset.single_le_sum (f := fun i => N (fun q : Fin n × κ => g ((i, q.1), q.2)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h := near (LinearMap.id (R := ℂ) (M := Fin n × κ → ℂ)) (fun w => le_refl _) xi yi (N v) (9 / 4 * m / D * N v) ((part x).trans Nx) ((part y).trans Ny.le) ((part (x - y)).trans close)
    have hx' : ∑ q, star (xi q) * (LinearMap.id (R := ℂ) (M := Fin n × κ → ℂ)) xi q = ((N (onto (cx (G i)) v) ^ 2 / D ^ 2 : ℝ) : ℂ) := by
      have a := askx (LinearMap.id (R := ℂ) (M := Fin n × κ → ℂ)) i
      have b : ask (LinearMap.id (R := ℂ) (M := Fin n × κ → ℂ)) (onto (cx (G i)) v) = ((N (onto (cx (G i)) v) ^ 2 : ℝ) : ℂ) := (N_sq' _).symm
      rw [b] at a; exact a.trans (by push_cast; ring)
    have hy' : ∑ q, star (yi q) * (LinearMap.id (R := ℂ) (M := Fin n × κ → ℂ)) yi q = ((N (onto (K i) v) ^ 2 : ℝ) : ℂ) := (N_sq' _).symm
    rw [hx', hy', ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have few2 : (∑ j with f j = i, N (onto (cx (L j)) v) ^ 2) / D ^ 2 ≤ 9 / 2 * m / D * N v ^ 2 :=
      (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => L0 j) (by positivity)).trans few'
    have few0 : 0 ≤ (∑ j with f j = i, N (onto (cx (L j)) v) ^ 2) / (D : ℝ) ^ 2 := div_nonneg (Finset.sum_nonneg fun j _ => L0 j) (by positivity)
    have tot : 2 * (9 / 4 * m / D * N v) * N v + 9 / 2 * m / D * N v ^ 2 ≤ 10 * m / D * N v ^ 2 := by
      have : 0 ≤ m / D * N v ^ 2 := by positivity
      calc _ = 9 * (m / D * N v ^ 2) := by ring
        _ ≤ 10 * (m / D * N v ^ 2) := by linarith
        _ = _ := by ring
    rw [add_div]
    calc _ = |(N (onto (cx (G i)) v) ^ 2 / D ^ 2 - N (onto (K i) v) ^ 2) + (∑ j with f j = i, N (onto (cx (L j)) v) ^ 2) / D ^ 2| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h (by rw [abs_of_nonneg few0]; exact few2)
      _ ≤ _ := tot
  · -- what is left
    have h := near (blocks T) (blocks_short T hT) x y (N v) (9 / 4 * m / D * N v) Nx Ny.le close
    have hy' : ∑ p, star (y p) * blocks T y p = ∑ i, ask T (onto (K i) v) := ask_blocks T K v
    have hx' : ∑ p, star (x p) * blocks T x p = ((D : ℂ) ^ 2)⁻¹ * ∑ i, ask T (onto (cx (G i)) v) := by
      rw [Finset.mul_sum]
      calc _ = ∑ i, ask T (fun q => x ((i, q.1), q.2)) := by simp only [Fintype.sum_prod_type, ask]; rfl
        _ = _ := Finset.sum_congr rfl fun i _ => askx T i
    rw [hx', hy'] at h
    have l : ‖((D : ℂ) ^ 2)⁻¹ * ∑ j, ask T (onto (cx (L j)) v)‖ ≤ 9 / 2 * m / D * N v ^ 2 := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]
      refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)).trans few'
      refine (cs _ _).trans ?_
      rw [sq]; exact mul_le_mul_of_nonneg_left (hT _) (N_nonneg _)
    have tot : 2 * (9 / 4 * m / D * N v) * N v + 9 / 2 * m / D * N v ^ 2 ≤ 10 * m / D * N v ^ 2 := by
      have : 0 ≤ m / D * N v ^ 2 := by positivity
      calc _ = 9 * (m / D * N v ^ 2) := by ring
        _ ≤ 10 * (m / D * N v ^ 2) := by linarith
        _ = _ := by ring
    rw [mul_add, add_sub_right_comm]
    exact ((norm_add_le _ _).trans (add_le_add h l)).trans tot

end Minimal.Stages
#print axioms Minimal.Stages.how_many
#print axioms Minimal.Stages.accuracy
