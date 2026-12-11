/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints_by_peeling_its_gaussian_rational_neighbour_into_rational_multiples_of_pure_joints
title: Every density of rank four is approached by the matrix of a mixture of joints, by peeling its Gaussian-rational
 neighbour into rational multiples of pure joints
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 11:23 Pacific: "proceed", to this seat's plan of 11:09 (step 2: the state clause on
 rank four). The builder's states_dense (row 107). The joint bridge's mixtures and their matrix (rhoJ, jvec,
 jweight, normSq_jvec), and row 181's gauss_toC.
status: THEOREMS, with no hypothesis.
statement:
 1. form_eq, diag_real, sum_ite_left, sum_ite_right, sum_ite_both, delta_form: the form of a matrix at a vector less
    a multiple of a unit vector.
 2. peel_form, peel_pos: a positive matrix less its pivot column times its own conjugate over the pivot is positive:
    its form at v is the matrix's form at v less a multiple of the pivot's unit vector.
 3. zero_diag: a positive matrix with a nought on its diagonal has nought on that row and column.
 4. gr_sub, gr_mul, gr_star, gr_div, gr_one, peel_gauss, clear_denoms: Gaussian-rational entries are kept by the
    peel; a Gaussian-rational vector has a whole multiple with Gaussian-whole entries.
 5. diag_re, decomp: every positive matrix with Gaussian-rational entries is a sum of rational positive multiples of
    v vᴴ, each v a nonzero Gaussian-rational vector, by peeling one pivot at a time.
 6. joint_of_gauss, gauss_density_is_rhoJ: every Gaussian-rational density of rank four is rhoJ of a mixture of
    joints with rational weights.
 7. every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints: with states_dense, every density
    of rank four is approached, entry by entry, as closely as one likes.
note: This is the state clause of KSaturationClosure for any representation of the two carriers' joint whose states
 are the joint bridge's mixtures and whose matrix is rhoJ: the pair fragment's (row 176) and the joint fragment's to
 come. The mixtures are of raw joints, entangled ones among them: this seat's reading, for the joint, of the
 author's word of 2026-11-28 15:49, "Mixtures of raw states only". No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFTarget_the_literal_saturation_K_gives_the_gaussian_rational_reading_which_gives_the_closure_reading_and_a_fragment_of_one_state_and_one_effect_fails_the_closure_reading
import Theorems.Thm_APFSib_the_world_of_two_pairs_with_meetings_has_complete_instruments_its_process_trees_give_the_carriers_maps_summing_to_one_and_act_on_the_joint_through_them

set_option autoImplicit false

open Matrix APFTarget

namespace APFSib.JointStates

section Forms

variable {n : ℕ}

theorem sum_ite_left (i : Fin n) (g : Fin n → Fin n → ℂ) :
    ∑ k, ∑ l, (if k = i then g k l else 0) = ∑ l, g i l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_ite_eq']
  simp

theorem sum_ite_right (i : Fin n) (g : Fin n → Fin n → ℂ) :
    ∑ k, ∑ l, (if l = i then g k l else 0) = ∑ k, g k i := by
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_ite_eq']
  simp

theorem sum_ite_both (i : Fin n) (g : Fin n → Fin n → ℂ) :
    ∑ k, ∑ l, (if k = i then (if l = i then g k l else 0) else 0) = g i i := by
  rw [sum_ite_left i (fun k l => if l = i then g k l else 0)]
  rw [Finset.sum_ite_eq']
  simp

theorem delta_form (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    ∑ k, ∑ l, star (v k - t * (if k = i then 1 else 0)) * M k l * (v l - t * (if l = i then 1 else 0)) =
      (∑ k, ∑ l, star (v k) * M k l * v l) - t * (∑ k, star (v k) * M k i) -
        star t * (∑ l, M i l * v l) + star t * t * M i i := by
  have e : ∀ k l, star (v k - t * (if k = i then 1 else 0)) * M k l * (v l - t * (if l = i then 1 else 0)) =
      star (v k) * M k l * v l - t * (if l = i then star (v k) * M k l else 0) -
        star t * (if k = i then M k l * v l else 0) +
        star t * t * (if k = i then (if l = i then M k l else 0) else 0) := by
    intro k l
    by_cases hk : k = i <;> by_cases hl : l = i <;> simp [hk, hl] <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_ite_right i (fun k l => star (v k) * M k l), sum_ite_left i (fun k l => M k l * v l),
    sum_ite_both i (fun k l => M k l)]

/-- The peeled matrix: the matrix less its pivot column times its own conjugate, over the pivot. -/
theorem peel_form (M : Matrix (Fin n) (Fin n) ℂ) (hM : Herm M) (i : Fin n) (hp : M i i ≠ 0) (v : Fin n → ℂ) :
    ∑ k, ∑ l, star (v k) * (M k l - (1 / M i i) * (M k i * star (M l i))) * v l =
      ∑ k, ∑ l, star (v k - ((∑ l, star (M l i) * v l) / M i i) * (if k = i then 1 else 0)) * M k l *
        (v l - ((∑ l, star (M l i) * v l) / M i i) * (if l = i then 1 else 0)) := by
  rw [delta_form]
  set B := ∑ l, star (M l i) * v l with hB
  have hA : ∑ k, star (v k) * M k i = star B := by
    rw [hB, Complex.star_def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Complex.star_def, star_mul', star_star, mul_comm]
  have hB' : ∑ l, M i l * v l = B := by
    rw [hB]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hM l i]
  have hpr : star (M i i) = M i i := (hM i i).symm
  have e : ∀ k l, star (v k) * (M k l - (1 / M i i) * (M k i * star (M l i))) * v l =
      star (v k) * M k l * v l - (1 / M i i) * ((star (v k) * M k i) * (star (M l i) * v l)) := by
    intro k l; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hA, hB', star_div₀, hpr]
  field_simp
  ring

theorem peel_pos (M : Matrix (Fin n) (Fin n) ℂ) (hM : Pos M) (i : Fin n) (hp : M i i ≠ 0) :
    Pos (Matrix.of fun k l => M k l - (1 / M i i) * (M k i * star (M l i))) := by
  have hpr : star (M i i) = M i i := (hM.1 i i).symm
  refine ⟨fun k l => ?_, fun v => ?_⟩
  · simp only [Matrix.of_apply, star_sub, star_mul', star_div₀, star_one, hpr, star_star]
    rw [hM.1 k l]
    ring
  · simp only [Matrix.of_apply]
    rw [peel_form M hM.1 i hp v]
    exact hM.2 _

theorem zero_diag (M : Matrix (Fin n) (Fin n) ℂ) (hM : Pos M) (i : Fin n) (h : M i i = 0) (j : Fin n) :
    M j i = 0 := by
  by_contra ha
  set a := M j i with hadef
  have hna : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  set r : ℝ := ((M j j).re + 1) / (2 * Complex.normSq a) with hr
  have hf := hM.2 (fun k => (if k = j then 1 else 0) - ((r : ℂ) * star a) * (if k = i then 1 else 0))
  rw [delta_form] at hf
  have hQ : ∑ k, ∑ l, star (if k = j then (1 : ℂ) else 0) * M k l * (if l = j then 1 else 0) = M j j := by
    have e : ∀ k l, star (if k = j then (1 : ℂ) else 0) * M k l * (if l = j then 1 else 0) =
        if k = j then (if l = j then M k l else 0) else 0 := by
      intro k l; by_cases hk : k = j <;> by_cases hl : l = j <;> simp [hk, hl]
    simp only [e]
    exact sum_ite_both j (fun k l => M k l)
  have hA : ∑ k, star (if k = j then (1 : ℂ) else 0) * M k i = a := by
    rw [Finset.sum_eq_single j]
    · simp [hadef]
    · intro k _ hk; simp [hk]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have hB : ∑ l, M i l * (if l = j then (1 : ℂ) else 0) = star a := by
    rw [Finset.sum_eq_single j]
    · simp [hadef, hM.1 j i]
    · intro l _ hl; simp [hl]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  rw [hQ, hA, hB, h, mul_zero, add_zero] at hf
  have hn : star a * a = ((Complex.normSq a : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have e1 : (r : ℂ) * star a * a = ((r * Complex.normSq a : ℝ) : ℂ) := by
    rw [mul_assoc, hn]; push_cast; ring
  have e2 : star ((r : ℂ) * star a) * star a = ((r * Complex.normSq a : ℝ) : ℂ) := by
    rw [star_mul', star_star, show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r, mul_assoc, mul_comm a, hn]
    push_cast; ring
  rw [e1, e2, Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at hf
  have : r * Complex.normSq a = ((M j j).re + 1) / 2 := by
    rw [hr]; field_simp
  linarith

end Forms

section Gauss

theorem gr_sub (z w : ℂ) (hz : ∃ p q : ℚ, z.re = p ∧ z.im = q) (hw : ∃ p q : ℚ, w.re = p ∧ w.im = q) :
    ∃ p q : ℚ, (z - w).re = p ∧ (z - w).im = q := by
  obtain ⟨a, b, ha, hb⟩ := hz
  obtain ⟨c, d, hc, hd⟩ := hw
  exact ⟨a - c, b - d, by simp [ha, hc], by simp [hb, hd]⟩

theorem gr_mul (z w : ℂ) (hz : ∃ p q : ℚ, z.re = p ∧ z.im = q) (hw : ∃ p q : ℚ, w.re = p ∧ w.im = q) :
    ∃ p q : ℚ, (z * w).re = p ∧ (z * w).im = q := by
  obtain ⟨a, b, ha, hb⟩ := hz
  obtain ⟨c, d, hc, hd⟩ := hw
  exact ⟨a * c - b * d, a * d + b * c, by simp [ha, hb, hc, hd], by simp [ha, hb, hc, hd]⟩

theorem gr_star (z : ℂ) (hz : ∃ p q : ℚ, z.re = p ∧ z.im = q) : ∃ p q : ℚ, (star z).re = p ∧ (star z).im = q := by
  obtain ⟨a, b, ha, hb⟩ := hz
  exact ⟨a, -b, by simp [ha], by simp [hb]⟩

theorem gr_div (z w : ℂ) (hz : ∃ p q : ℚ, z.re = p ∧ z.im = q) (hw : ∃ p q : ℚ, w.re = p ∧ w.im = q) :
    ∃ p q : ℚ, (z / w).re = p ∧ (z / w).im = q := by
  obtain ⟨a, b, ha, hb⟩ := hz
  obtain ⟨c, d, hc, hd⟩ := hw
  refine ⟨(a * c + b * d) / (c * c + d * d), (b * c - a * d) / (c * c + d * d), ?_, ?_⟩
  · rw [Complex.div_re, Complex.normSq_apply, ha, hb, hc, hd]; push_cast; ring
  · rw [Complex.div_im, Complex.normSq_apply, ha, hb, hc, hd]; push_cast; ring

theorem gr_one : ∃ p q : ℚ, (1 : ℂ).re = p ∧ (1 : ℂ).im = q := ⟨1, 0, by simp, by simp⟩

theorem peel_gauss {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hG : GaussRat M) (i : Fin n) :
    GaussRat (Matrix.of fun k l => M k l - (1 / M i i) * (M k i * star (M l i))) := by
  intro k l
  simp only [Matrix.of_apply]
  exact gr_sub _ _ (hG k l) (gr_mul _ _ (gr_div _ _ gr_one (hG i i)) (gr_mul _ _ (hG k i) (gr_star _ (hG l i))))

/-- A vector with Gaussian-rational entries has a whole multiple with Gaussian-whole entries. -/
theorem clear_denoms {n : ℕ} (v : Fin n → ℂ) (hv : ∀ k, ∃ p q : ℚ, (v k).re = p ∧ (v k).im = q) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ a b : ℤ, (N : ℂ) * v k = ⟨(a : ℝ), (b : ℝ)⟩ := by
  choose p q hp hq using hv
  refine ⟨∏ k, ((p k).den * (q k).den), Finset.prod_pos (fun k _ => Nat.mul_pos (p k).den_pos (q k).den_pos),
    fun k => ?_⟩
  have hdp : (p k).den ∣ ∏ k, ((p k).den * (q k).den) :=
    (Nat.dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
  have hdq : (q k).den ∣ ∏ k, ((p k).den * (q k).den) :=
    (Nat.dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
  obtain ⟨A, hA⟩ := hdp
  obtain ⟨B, hB⟩ := hdq
  refine ⟨(p k).num * A, (q k).num * B, Complex.ext ?_ ?_⟩
  · rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hp, hA]
    have := Rat.mul_den_eq_num (p k)
    have h' : ((p k : ℝ)) * ((p k).den : ℝ) = ((p k).num : ℝ) := by exact_mod_cast this
    push_cast
    linear_combination (A : ℝ) * h'
  · rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, hq, hB]
    have := Rat.mul_den_eq_num (q k)
    have h' : ((q k : ℝ)) * ((q k).den : ℝ) = ((q k).num : ℝ) := by exact_mod_cast this
    push_cast
    linear_combination (B : ℝ) * h'

end Gauss

section Decomp

variable {n : ℕ}

theorem diag_re (M : Matrix (Fin n) (Fin n) ℂ) (hM : Pos M) (i : Fin n) : (M i i).im = 0 ∧ 0 ≤ (M i i).re := by
  refine ⟨?_, ?_⟩
  · have h := hM.1 i i
    have := congrArg Complex.im h
    simp at this
    linarith
  · have hf := hM.2 (fun k => if k = i then 1 else 0)
    have e : ∀ k l, star (if k = i then (1 : ℂ) else 0) * M k l * (if l = i then 1 else 0) =
        if k = i then (if l = i then M k l else 0) else 0 := by
      intro k l; by_cases hk : k = i <;> by_cases hl : l = i <;> simp [hk, hl]
    simp only [e] at hf
    rwa [sum_ite_both i (fun k l => M k l)] at hf

/-- **The rank-one peeling.** Every positive matrix with Gaussian-rational entries whose diagonal is nought from the
index `k` on is a sum of rational positive multiples of `v vᴴ`, each `v` a nonzero Gaussian-rational vector. -/
theorem decomp : ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Pos M → GaussRat M →
    (∀ j : Fin n, k ≤ j.val → M j j = 0) →
    ∃ (m : ℕ) (d : Fin m → ℚ) (v : Fin m → Fin n → ℂ), (∀ t, 0 < d t) ∧ (∀ t, v t ≠ 0) ∧
      (∀ t a, ∃ p q : ℚ, (v t a).re = p ∧ (v t a).im = q) ∧
      ∀ a b, M a b = ∑ t, ((d t : ℝ) : ℂ) * (v t a * star (v t b)) := by
  intro k
  induction k with
  | zero =>
    intro M hM _ hz
    refine ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun a b => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_diag M hM b (hz b (Nat.zero_le _)) a
  | succ k ih =>
    intro M hM hG hz
    by_cases hk : k < n
    · set i : Fin n := ⟨k, hk⟩ with hi
      have hzk : ∀ j : Fin n, k + 1 ≤ j.val → M j i = 0 := by
        intro j hj
        have h1 := zero_diag M hM j (hz j hj) i
        rw [hM.1 i j, h1, star_zero]
      by_cases hp : M i i = 0
      · refine ih M hM hG (fun j hj => ?_)
        rcases Nat.lt_or_ge k j.val with h | h
        · exact hz j h
        · have : j = i := Fin.ext (by simp [hi]; omega)
          rw [this, hp]
      · obtain ⟨pr, pi, hpr, hpi⟩ := hG i i
        have hre := diag_re M hM i
        have hMi : M i i = ((pr : ℝ) : ℂ) := Complex.ext (by simp [hpr]) (by simp [hre.1])
        have hpr0 : (pr : ℝ) ≠ 0 := by
          intro h0; apply hp; rw [hMi, h0, Complex.ofReal_zero]
        have hpr_pos : (0 : ℚ) < pr := by
          have : (0 : ℝ) ≤ pr := hpr ▸ hre.2
          exact_mod_cast lt_of_le_of_ne this (Ne.symm hpr0)
        have hz' : ∀ j : Fin n, k ≤ j.val →
            (Matrix.of fun a b => M a b - (1 / M i i) * (M a i * star (M b i))) j j = 0 := by
          intro j hj
          rcases Nat.lt_or_ge k j.val with h | h
          · simp only [Matrix.of_apply, hz j h, hzk j h, zero_mul, mul_zero, sub_zero]
          · have : j = i := Fin.ext (by simp [hi]; omega)
            rw [this]
            simp only [Matrix.of_apply]
            have hst : star (M i i) = M i i := (hM.1 i i).symm
            rw [hst]
            field_simp
            ring
        obtain ⟨m, d, v, hd, hv, hvg, hsum⟩ := ih (Matrix.of fun a b => M a b - (1 / M i i) * (M a i * star (M b i)))
          (peel_pos M hM i hp) (peel_gauss M hG i) hz'
        refine ⟨m + 1, Fin.cons (1 / pr) d, Fin.cons (fun a => M a i) v, ?_, ?_, ?_, fun a b => ?_⟩
        · intro t
          refine Fin.cases ?_ (fun t => ?_) t
          · simp only [Fin.cons_zero]; positivity
          · simp only [Fin.cons_succ]; exact hd t
        · intro t
          refine Fin.cases ?_ (fun t => ?_) t
          · simp only [Fin.cons_zero]
            intro h0
            exact hp (congrFun h0 i)
          · simp only [Fin.cons_succ]; exact hv t
        · intro t
          refine Fin.cases ?_ (fun t => ?_) t
          · simp only [Fin.cons_zero]; exact fun a => hG a i
          · simp only [Fin.cons_succ]; exact hvg t
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← hsum a b]
          simp only [Matrix.of_apply]
          rw [hMi]
          push_cast
          ring
    · refine ih M hM hG (fun j hj => ?_)
      exact absurd j.isLt (by omega)

end Decomp

section Joint

open APFSib.JointBridge

/-- A Gaussian-whole vector of four as a joint. -/
theorem joint_of_gauss (a b : Fin 4 → ℤ) :
    ∃ J : APFPaper6.TwoWays.Joint2, jvec J = fun k => (⟨(a k : ℝ), (b k : ℝ)⟩ : ℂ) := by
  set z : Fin 2 × Fin 2 → GaussianInt := fun c => ⟨a (corners c), b (corners c)⟩ with hz
  refine ⟨(⟨(z (0, 0)).re, (z (0, 0)).im, (z (0, 1)).re, (z (0, 1)).im⟩,
    ⟨(z (1, 0)).re, (z (1, 0)).im, (z (1, 1)).re, (z (1, 1)).im⟩), ?_⟩
  funext k
  have h := congrFun (APFSib.MeetWorldThm.gauss_toC z) (corners.symm k)
  simp only [jvec]
  rw [← h, hz]
  simp only [Equiv.apply_symm_apply]
  apply Complex.ext <;> simp [GaussianInt.toComplex_def]

/-- **Every Gaussian-rational density of rank four is the matrix of a mixture of joints.** -/
theorem gauss_density_is_rhoJ (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hρ : Density ρ) (hG : GaussRat ρ) :
    ∃ σ : JMix, rhoJ σ = ρ := by
  obtain ⟨m, d, v, hd, hv, hvg, hsum⟩ := decomp 4 ρ hρ.1 hG (fun j hj => absurd j.isLt (by omega))
  choose N hNpos hNint using fun t => clear_denoms (v t) (hvg t)
  choose a b hab using hNint
  choose J hJ using fun t => joint_of_gauss (a t) (b t)
  have hjv : ∀ t k, jvec (J t) k = (N t : ℂ) * v t k := by
    intro t k
    rw [hJ t, hab t k]
  have hnv : ∀ t, (0 : ℝ) < ∑ k, Complex.normSq (v t k) := by
    intro t
    obtain ⟨k, hk⟩ : ∃ k, v t k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv t (funext hc)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk)
      (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (v t k)) (Finset.mem_univ k))
  have hjw : ∀ t, (jweight (J t) : ℝ) = (N t : ℝ) ^ 2 * ∑ k, Complex.normSq (v t k) := by
    intro t
    rw [← normSq_jvec]
    simp only [hjv, Complex.normSq_mul, Complex.normSq_natCast, Finset.mul_sum]
    ring_nf
  have hjw0 : ∀ t, jweight (J t) ≠ 0 := by
    intro t h0
    have h1 := hjw t
    rw [h0, Int.cast_zero] at h1
    have hN : (0 : ℝ) < (N t : ℝ) := by exact_mod_cast hNpos t
    have h2 : (0 : ℝ) < (N t : ℝ) ^ 2 * ∑ k, Complex.normSq (v t k) := mul_pos (pow_pos hN 2) (hnv t)
    linarith
  set w : Fin m → ℚ := fun t => d t * ((jweight (J t) : ℚ) / ((N t : ℚ) ^ 2)) with hw
  have hwr : ∀ t, ((w t : ℚ) : ℝ) = (d t : ℝ) * ∑ k, Complex.normSq (v t k) := by
    intro t
    have hN : (0 : ℝ) < (N t : ℝ) := by exact_mod_cast hNpos t
    simp only [hw]
    push_cast
    rw [hjw t]
    field_simp
  have hdiag : ∀ k, (ρ k k).re = ∑ t, (d t : ℝ) * Complex.normSq (v t k) := by
    intro k
    rw [hsum k k, Complex.re_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Complex.star_def, Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hsumw : ∑ t, w t = 1 := by
    have h1 : (∑ t, ((w t : ℚ) : ℝ)) = 1 := by
      simp only [hwr, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← hdiag]
      have := congrArg Complex.re hρ.2
      simpa [APFTarget.tr, Complex.re_sum] using this
    exact_mod_cast h1
  refine ⟨⟨m, fun t => (w t, J t), fun t => ⟨?_, hjw0 t⟩, hsumw⟩, ?_⟩
  · simp only [hw]
    have := (hd t).le
    have h2 : (0 : ℚ) ≤ (jweight (J t) : ℚ) / ((N t : ℚ) ^ 2) := by
      have : (0 : ℤ) ≤ jweight (J t) := by unfold jweight APFPaper6.TurnRule3.weight; positivity
      positivity
    positivity
  · ext k l
    simp only [rhoJ, ketN]
    rw [hsum k l]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hjv t k, hjv t l, hwr t]
    have hN : (0 : ℝ) < (N t : ℝ) := by exact_mod_cast hNpos t
    have hjr := hjw t
    have hjr0 : (jweight (J t) : ℝ) ≠ 0 := by exact_mod_cast hjw0 t
    rw [star_mul', show star ((N t : ℕ) : ℂ) = ((N t : ℕ) : ℂ) from Complex.conj_natCast _]
    rw [div_eq_mul_inv, hjr]
    push_cast
    have hs : (∑ i, ((Complex.normSq (v t i) : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sum]; exact_mod_cast (hnv t).ne'
    have hNc : ((N t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hNpos t).ne'
    field_simp

/-- **The state clause on rank four.** Every density matrix of rank four is approached, entry by entry, as closely
as one likes, by the matrix of a mixture of joints. -/
theorem every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints
    (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hρ : Density ρ) (ε : ℝ) (hε : 0 < ε) : ∃ σ : JMix, Near ε (rhoJ σ) ρ := by
  obtain ⟨ρ', hd, hg, hn⟩ := states_dense ρ hρ ε hε
  obtain ⟨σ, hσ⟩ := gauss_density_is_rhoJ ρ' hd hg
  exact ⟨σ, hσ ▸ hn⟩

end Joint

end APFSib.JointStates
