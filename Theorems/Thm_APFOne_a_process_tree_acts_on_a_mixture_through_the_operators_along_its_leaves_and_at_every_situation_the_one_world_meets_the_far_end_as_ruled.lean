/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 305, 2026-11-30; not gated, not reviewed)
name: APFOne_a_process_tree_acts_on_a_mixture_through_the_operators_along_its_leaves_and_at_every_situation_the_one_world_meets_the_far_end_as_ruled
title: A process tree acts on a mixture through the operators along its leaves, and at every situation the one world,
 its four instruments' labelled trees as measurements and their process trees as processes, meets the far end as ruled
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 06:42 Pacific: "Yes" (RULING of 06:45: a process of the one world
 includes a steered tree of its instruments, the partner's records read for the steering and then forgotten). The
 rulings of 2026-11-28 15:49 ("Mixtures of raw states only") and 16:22 (KProcess read as the unitary closure; row 117,
 KProcessUnitary and StrongTargetAsRuled). This seat's pass 305 Def (leafN, leafK, mixAct, treeProcs), pass 304
 (row 173: ad_of_sandwich, quarterRaw_chan_shape and the Gaussian maps) and pass 295 (process trees and
 every_unitary_is_approached_by_a_process_tree). Sib's row 171, whose representation (rhoOf, eff and her fields), sem
 and closure steps this file follows; her steering lemmas small_entries, small_of_PCf and PCf_of_posContraction; and
 her row 115 (every density approached by a mixture's matrix). The bridge (row 112: rhoOf, states_density, weight_pos,
 normSq_vec).
status: PROVED, from the files named; the last theorem has no hypothesis.
statement: in words.
 1. (act_leaves, leaves_sum_one) A process tree's channel is the sum over its leaves of the channels of the operators
    along them, and those operators' squares sum to one.
 2. (rhoOf_mixAct) Suppose every leaf leaves of every raw number of weight other than nought a rational share of its
    weight, along a raw number's vector. Then the tree's act on a mixture has as its matrix the sum over the leaves of
    the operators' channels of the mixture's matrix.
 3. (density_posContraction, small_rhoOf) A two by two density is a positive contraction, so every mixture's matrix
    is small in the form with bound one.
 4. (gform_one, gform_mul, leafK_gform, shares_of_gform) Operators that are a rational-sized scalar times a Gaussian
    matrix are closed under products, and such an operator meets the hypothesis of 2.
 5. (far_end_as_ruled_of_the_shapes) Take instruments of the four shapes of row 171, whose turn and quarter turn have
    the shapes as channels too, and whose every branch map is a rational-sized scalar times a Gaussian matrix. Then at
    every situation s0 the fragment of labelled trees, with the process trees at s0 as its processes, meets
    StrongTargetAsRuled. Its representation is row 171's: rhoOf, eff, rank two. It meets:
    - item (vi), each process acting through the operators along its leaves;
    - KSaturationClosure, as in row 171;
    - KProcessUnitary: for every unitary Q and ε above nought, some process tree's act on every mixture has a matrix
      ε-near Q times the mixture's matrix times Q's adjoint, entry by entry.
 6. (inv_coin_rat, scale_gTotal_rat, scale_wTotal_rat, gadgetRaw_gform, xreadRaw_gform, quarterRaw_gform) Each
    branch of the world's clean gadget, x-reading, quarter word and weak gadget is a rational-sized scalar times a
    Gaussian matrix the world's runs leave.
 7. (the_one_world_meets_the_far_end_as_ruled) There are instruments at every situation whose operators and next
    situations are exactly the world's clean gadget, x-reading, quarter word and weak gadget. At every situation s0,
    the fragment of their labelled trees, with the process trees at s0 as its processes, meets StrongTargetAsRuled.
note: Every statement is about the SUPPLIED one world, read by the bridge's mixtures and the labelled trees.
 Nothing is derived from the inputs. A process is a steered tree whose outcomes are summed, as the author ruled at
 06:42. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a probability.
-/
import Definitions.Def_APFOne_AProcessTreesLeavesTheirOperatorsAndItsActOnAMixtureNumberByNumberAndTheProcessesOfTheFragmentOfLabelledTrees
import Theorems.Thm_APFOne_the_one_worlds_four_instruments_meet_the_closure_reading_and_their_process_trees_come_near_every_unitary_at_every_situation
import Definitions.Def_APFTarget_KProcessReadAsTheUnitaryClosureAndTheFarEndAsRuled

set_option autoImplicit false
open Matrix APFSib.Steering APFSib.Fragment APFProc.Channels APFProc.Trees APFBridge APFPaper6.TurnRule3
open APFOne.TreeMix

namespace APFOne.TreeMixThm

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-- A product's channel is its factors' channels in turn. -/
theorem ad_mul (P Q ρ : M2) : ad (P * Q) ρ = ad P (ad Q ρ) := by
  simp only [ad, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The unit's channel leaves every matrix as it is. -/
theorem ad_one (ρ : M2) : ad 1 ρ = ρ := by simp [ad]

/-- A tree's channel is the sum over its leaves of the channels of the operators along them. -/
theorem act_leaves {s : S} (t : PTree A sem s) (ρ : M2) : APFProc.Trees.act t ρ = ∑ l, ad (leafK t l) ρ := by
  induction t generalizing ρ with
  | done s =>
    show ρ = ∑ l : Fin 1, ad 1 ρ
    simp [ad_one]
  | step s a child ih =>
    simp only [APFProc.Trees.act, ih]
    rw [show (∑ x, ∑ l, ad (leafK (child x) l) (ad ((sem s a).K x) ρ)) =
        ∑ p : (j : Fin (sem s a).n) × Fin (leafN (child j)), ad (leafK (child p.1) p.2) (ad ((sem s a).K p.1) ρ)
        from (Fintype.sum_sigma (fun p : (j : Fin (sem s a).n) × Fin (leafN (child j)) =>
          ad (leafK (child p.1) p.2) (ad ((sem s a).K p.1) ρ))).symm]
    show _ = ∑ l : Fin (∑ j, leafN (child j)), _
    refine Fintype.sum_equiv (finSigmaFinEquiv (n := fun j => leafN (child j))) _ _ (fun x => ?_)
    simp only [leafK, ad_mul]
    rw [Equiv.symm_apply_apply]

/-- The operators along a tree's leaves sum to one. -/
theorem leaves_sum_one {s : S} (t : PTree A sem s) : ∑ l, (leafK t l)ᴴ * leafK t l = 1 := by
  induction t with
  | done s =>
    show ∑ l : Fin 1, (1 : M2)ᴴ * 1 = 1
    simp
  | step s a child ih =>
    have : ∑ l, (leafK (PTree.step s a child) l)ᴴ * leafK (PTree.step s a child) l =
        ∑ j, ((sem s a).K j)ᴴ * (∑ l, (leafK (child j) l)ᴴ * leafK (child j) l) * (sem s a).K j := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      rw [show (∑ j, ∑ l, ((sem s a).K j)ᴴ * ((leafK (child j) l)ᴴ * leafK (child j) l) * (sem s a).K j) =
          ∑ p : (j : Fin (sem s a).n) × Fin (leafN (child j)),
            ((sem s a).K p.1)ᴴ * ((leafK (child p.1) p.2)ᴴ * leafK (child p.1) p.2) * (sem s a).K p.1
          from (Fintype.sum_sigma (fun p : (j : Fin (sem s a).n) × Fin (leafN (child j)) =>
            ((sem s a).K p.1)ᴴ * ((leafK (child p.1) p.2)ᴴ * leafK (child p.1) p.2) * (sem s a).K p.1)).symm]
      show ∑ l : Fin (∑ j, leafN (child j)), _ = _
      refine (Fintype.sum_equiv (finSigmaFinEquiv (n := fun j => leafN (child j))) _ _ (fun x => ?_)).symm
      simp only [leafK, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [Equiv.symm_apply_apply]
    rw [this]
    simp only [ih, Matrix.mul_one]
    exact (sem s a).sum_one


open APFSib.Steering in
/-- The squared sizes a tree's leaves leave of a vector sum to its squared size. -/
theorem nsq_leaves {s : S} (t : PTree A sem s) (a : Fin 2 → ℂ) : ∑ l, nsq ((leafK t l) *ᵥ a) = nsq a := by
  have h : (((∑ l, nsq ((leafK t l) *ᵥ a) : ℝ)) : ℂ) = ((nsq a : ℝ) : ℂ) := by
    push_cast
    simp only [← form_one, ← form_conj, Matrix.mul_one]
    rw [← APFSib.Steering.form_finsum, leaves_sum_one]
  exact_mod_cast h

/-- A scaled vector's squared size is the scale's squared size times the vector's. -/
theorem nsq_smul (c : ℂ) (a : Fin 2 → ℂ) : nsq (c • a) = Complex.normSq c * nsq a := by
  simp only [nsq, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]; ring

/-- A raw number's vector has the number's weight as its squared size. -/
theorem nsq_vec (u : Num4) : nsq (vec u) = (weight u : ℝ) := by
  rw [← normSq_vec]; simp [nsq, Fin.sum_univ_two]

/-- A scaled vector's matrix is the scale's squared size times the vector's matrix. -/
theorem ket_smul (c : ℂ) (a : Fin 2 → ℂ) : ket (c • a) = ((Complex.normSq c : ℝ) : ℂ) • ket a := by
  ext i j
  simp only [ket, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]; ring

/-- An operator's channel sends a vector's matrix to the matrix of what it leaves of the vector. -/
theorem ad_ket (L : M2) (a : Fin 2 → ℂ) : ad L (ket a) = ket (L *ᵥ a) := by
  ext i j
  simp only [ad, ket, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    star_add, star_mul', RCLike.star_def]
  ring

/-- A mixture's matrix as a sum of its numbers' matrices, each over the number's weight. -/
theorem rhoOf_eq (σ : Mix) : rhoOf σ =
    ∑ k, ((((σ.2.1 k).1 : ℝ) / (weight (σ.2.1 k).2 : ℝ) : ℝ) : ℂ) • ket (vec (σ.2.1 k).2) := by
  ext i j
  simp [rhoOf, Matrix.sum_apply]

/-- A channel of a weighted sum is the weighted sum of the channels. -/
theorem ad_sum_smul {ι : Type} [Fintype ι] (L : M2) (c : ι → ℂ) (K : ι → M2) :
    ad L (∑ i, c i • K i) = ∑ i, c i • ad L (K i) := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Where a rational share exists, the share chosen is one. -/
theorem leafShare_spec (x : Fin 2 → ℂ) (v : Num4)
    (h : ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (weight v : ℝ) = nsq x) :
    0 ≤ leafShare x v ∧ (leafShare x v : ℝ) * (weight v : ℝ) = nsq x := by
  unfold leafShare
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Where a raw number along the vector exists, the number chosen is one. -/
theorem leafNum_spec (x : Fin 2 → ℂ) (h : ∃ u : Num4, weight u ≠ 0 ∧ ∃ c : ℂ, x = c • vec u) :
    weight (leafNum x) ≠ 0 ∧ ∃ c : ℂ, x = c • vec (leafNum x) := by
  unfold leafNum
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- One number and one leaf: weighed as the act weighs it, the number it is sent to gives the matrix of what the
leaf leaves of the number, over the number's weight. -/
theorem component (w r : ℚ) (v u : Num4) (x : Fin 2 → ℂ) (c : ℂ) (hv : weight v ≠ 0) (hu : weight u ≠ 0)
    (hr : (r : ℝ) * (weight v : ℝ) = nsq x) (hx : x = c • vec u) :
    ((((w * r : ℚ) : ℝ) / (weight u : ℝ) : ℝ) : ℂ) • ket (vec u) = ((((w : ℝ) / (weight v : ℝ)) : ℝ) : ℂ) • ket x := by
  have hv' := weight_pos v hv
  have hu' := weight_pos u hu
  rw [hx, ket_smul, smul_smul]
  rw [hx, nsq_smul, nsq_vec] at hr
  congr 1
  push_cast
  field_simp
  have : ((r : ℝ) : ℂ) * ((weight v : ℝ) : ℂ) = ((Complex.normSq c : ℝ) : ℂ) * ((weight u : ℝ) : ℂ) := by
    exact_mod_cast hr
  push_cast at this
  linear_combination (w : ℂ) * this


/-- Where every leaf leaves of every number of weight other than nought a rational share of its weight, along a raw
number's vector, a tree acts on a mixture's matrix through the operators along its leaves. -/
theorem rhoOf_mixAct {s : S} (t : PTree A sem s) (σ : Mix)
    (hX : ∀ v : Num4, weight v ≠ 0 → ∀ l,
      (∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (weight v : ℝ) = nsq ((leafK t l) *ᵥ vec v)) ∧
      (∃ u : Num4, weight u ≠ 0 ∧ ∃ c : ℂ, (leafK t l) *ᵥ vec v = c • vec u)) :
    rhoOf (mixAct t σ) = ∑ l, ad (leafK t l) (rhoOf σ) := by
  obtain ⟨m, c, hpos, hsum⟩ := σ
  -- the shares along the leaves of one number sum to one
  have hshare : ∀ i, ∑ l, leafShare ((leafK t l) *ᵥ vec (c i).2) (c i).2 = 1 := by
    intro i
    have hv := (hpos i).2
    have h1 : ((∑ l, leafShare ((leafK t l) *ᵥ vec (c i).2) (c i).2 : ℚ) : ℝ) * (weight (c i).2 : ℝ) =
        (weight (c i).2 : ℝ) := by
      push_cast
      rw [Finset.sum_mul]
      simp only [fun l => (leafShare_spec _ _ (hX _ hv l).1).2]
      rw [nsq_leaves, nsq_vec]
    have h2 : ((∑ l, leafShare ((leafK t l) *ᵥ vec (c i).2) (c i).2 : ℚ) : ℝ) = 1 := by
      have := weight_pos _ hv
      field_simp at h1
      nlinarith [h1]
    exact_mod_cast h2
  -- the total is one
  have hT : ∑ k, mixQ t ⟨m, c, hpos, hsum⟩ k = 1 := by
    unfold mixQ
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin m × Fin (leafN t) => (c p.1).1 * leafShare ((leafK t p.2) *ᵥ vec (c p.1).2) (c p.1).2)
      (fun k => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hshare, mul_one]
    exact hsum
  unfold mixAct
  rw [dif_pos (by rw [hT]; norm_num)]
  rw [rhoOf_eq, rhoOf_eq]
  simp only [hT, div_one]
  refine (Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin m × Fin (leafN t) =>
      (((((c p.1).1 * leafShare ((leafK t p.2) *ᵥ vec (c p.1).2) (c p.1).2 : ℚ) : ℝ) /
        (weight (leafNum ((leafK t p.2) *ᵥ vec (c p.1).2)) : ℝ) : ℝ) : ℂ) •
        ket (vec (leafNum ((leafK t p.2) *ᵥ vec (c p.1).2))))
    (fun k => rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [ad_sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ad_ket]
  have hv := (hpos i).2
  obtain ⟨hu, cc, hcc⟩ := leafNum_spec _ (hX _ hv l).2
  exact component _ _ _ _ _ cc hv hu (leafShare_spec _ _ (hX _ hv l).1).2 hcc


/-- A two by two density is a positive contraction: one minus it is the density's form at the vector turned a
quarter and conjugated. -/
theorem density_posContraction (ρ : M2) (h : APFTarget.Density ρ) : APFTarget.PosContraction ρ := by
  obtain ⟨⟨hH, hP⟩, htr⟩ := h
  refine ⟨⟨hH, hP⟩, ⟨fun i j => ?_, fun v => ?_⟩⟩
  · have h1 : (1 : M2) j i = star ((1 : M2) i j) := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
    rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, h1, hH i j]
  · have hw := hP ![-star (v 1), star (v 0)]
    simp only [APFTarget.tr, Fin.sum_univ_two] at htr
    have heq : (∑ i, ∑ j, star (v i) * (1 - ρ) i j * v j) =
        ∑ i, ∑ j, star (![-star (v 1), star (v 0)] i) * ρ i j * ![-star (v 1), star (v 0)] j := by
      simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]
      linear_combination (-(star (v 0) * v 0 + star (v 1) * v 1)) * htr
    rw [heq]; exact hw

/-- So the matrix of every mixture is small in the form with bound one. -/
theorem small_rhoOf (σ : Mix) : Small 1 (rhoOf σ) :=
  small_of_PCf (PCf_of_posContraction _ (density_posContraction _ (states_density σ)))


/-- The unit matrix is a rational-sized scalar times a matrix of Gaussian numbers. -/
theorem gform_one : ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
    (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (1 : M2) = lam • G := by
  refine ⟨1, 1, 1, by simp, fun i j => ?_, by simp⟩
  by_cases hij : i = j
  · exact ⟨1, by subst hij; simp⟩
  · exact ⟨0, by simp [Matrix.one_apply_ne hij]⟩

/-- So is a product of two such. -/
theorem gform_mul (K1 K2 : M2)
    (h1 : ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K1 = lam • G)
    (h2 : ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K2 = lam • G) :
    ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K1 * K2 = lam • G := by
  obtain ⟨l1, r1, G1, hr1, hG1, rfl⟩ := h1
  obtain ⟨l2, r2, G2, hr2, hG2, rfl⟩ := h2
  choose z1 hz1 using hG1
  choose z2 hz2 using hG2
  refine ⟨l1 * l2, r1 * r2, G1 * G2, by rw [Complex.normSq_mul, hr1, hr2]; push_cast; ring,
    fun i j => ⟨∑ k, z1 i k * z2 k j, ?_⟩, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩
  simp only [Matrix.mul_apply, hz1, hz2, map_sum, map_mul]

/-- Every leaf's operator is such, where every branch map of every instrument is. -/
theorem leafK_gform
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    {s : S} (t : PTree A sem s) (l : Fin (leafN t)) :
    ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ leafK t l = lam • G := by
  induction t with
  | done s => exact gform_one
  | step s a child ih => exact gform_mul _ _ (ih _ _) (hG _ _ _)

/-- A Gaussian vector is the vector of a raw number. -/
theorem gauss_vec (y : Fin 2 → GaussianInt) :
    (fun i => GaussianInt.toComplex (y i)) = vec ⟨(y 0).re, (y 0).im, (y 1).re, (y 1).im⟩ := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [vec, APFBridge.cpart, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

/-- A raw number of weight nought has the vector nought. -/
theorem vec_eq_zero (u : Num4) (h : weight u = 0) : vec u = 0 := by
  have hr : u.r = 0 := by unfold weight at h; nlinarith [sq_nonneg u.r, sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
  have hx : u.x = 0 := by unfold weight at h; nlinarith [sq_nonneg u.r, sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
  have hy : u.y = 0 := by unfold weight at h; nlinarith [sq_nonneg u.r, sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
  have hz : u.z = 0 := by unfold weight at h; nlinarith [sq_nonneg u.r, sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [vec, APFBridge.cpart, hr, hx, hy, hz]

/-- An operator that is a rational-sized scalar times a Gaussian matrix leaves of every raw number a rational share
of its weight, along a raw number's vector. -/
theorem shares_of_gform (K : M2)
    (hK : ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K = lam • G)
    (v : Num4) (hv : weight v ≠ 0) :
    (∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (weight v : ℝ) = nsq (K *ᵥ vec v)) ∧
    (∃ u : Num4, weight u ≠ 0 ∧ ∃ c : ℂ, K *ᵥ vec v = c • vec u) := by
  obtain ⟨lam, r, G, hr, hG, rfl⟩ := hK
  choose z hz using hG
  obtain ⟨zv, hzv⟩ : ∃ zv : Fin 2 → GaussianInt, vec v = fun i => GaussianInt.toComplex (zv i) := by
    refine ⟨fun i => if i = 0 then ⟨v.r, v.x⟩ else ⟨v.y, v.z⟩, ?_⟩
    funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [vec, APFBridge.cpart, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  set y : Fin 2 → GaussianInt := fun i => ∑ k, z i k * zv k with hy
  have hGv : G *ᵥ vec v = vec ⟨(y 0).re, (y 0).im, (y 1).re, (y 1).im⟩ := by
    rw [← gauss_vec, hzv]
    funext i
    simp [Matrix.mulVec, dotProduct, hz, hy, map_mul]
  have hKv : (lam • G) *ᵥ vec v = lam • vec ⟨(y 0).re, (y 0).im, (y 1).re, (y 1).im⟩ := by
    rw [Matrix.smul_mulVec, hGv]
  set u : Num4 := ⟨(y 0).re, (y 0).im, (y 1).re, (y 1).im⟩ with hu
  have hr0 : (0 : ℝ) ≤ r := by rw [← hr]; exact Complex.normSq_nonneg _
  have hwv := weight_pos v hv
  by_cases hu0 : weight u = 0
  · have hx : (lam • G) *ᵥ vec v = 0 := by rw [hKv, vec_eq_zero u hu0, smul_zero]
    refine ⟨⟨0, le_refl 0, ?_⟩, ⟨e1, by decide, 0, by rw [hx, zero_smul]⟩⟩
    rw [hx]; simp [nsq]
  · have hwu : (0 : ℝ) ≤ (weight u : ℝ) := (weight_pos u hu0).le
    refine ⟨⟨r * weight u / weight v, ?_, ?_⟩, ⟨u, hu0, lam, hKv⟩⟩
    · have : (0 : ℚ) ≤ r := by exact_mod_cast hr0
      have hwvq : (0 : ℚ) < weight v := by exact_mod_cast hwv
      have hwuq : (0 : ℚ) ≤ weight u := by exact_mod_cast hwu
      positivity
    · rw [hKv, nsq_smul, nsq_vec, hr]
      push_cast
      field_simp


open APFSib.Tuple APFSib.Measure APFSib.WorldClosure in
/-- For instruments of the four shapes, whose turn and quarter turn have the shapes as channels too, and whose every
branch map is a rational-sized scalar times a Gaussian matrix, the fragment of labelled trees at every situation, with
the process trees as its processes, meets the far end as ruled. -/
theorem far_end_as_ruled_of_the_shapes (q : ℝ) (hq : 0 < q)
    (hT : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (u : Fin (sem s a).n → ℂ) (j0 : Fin (sem s a).n),
      (∀ j, (sem s a).next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j = ((w j : ℝ) : ℂ) • ((D (u j))ᴴ * F * D (u j)))
    (hR : ∀ s, ∃ (a : A s) (v : ℂ) (wR : Fin (sem s a).n → ℝ) (pos : Fin (sem s a).n → Bool)
      (x : Fin (sem s a).n → (Fin 2 → ℂ)),
      ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
      ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
      ∀ j F, PCf F → ((sem s a).K j)ᴴ * F * (sem s a).K j =
        ((wR j * (form F (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v))
    (hQ : ∀ s, ∃ (a : A s) (m m' : ℕ) (e : Fin (sem s a).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, (Wm i)ᴴ * Wm i = 1) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inl i)))ᴴ * F * (sem s a).K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α i) * Q * D (β i))ᴴ * F * (D (α i) * Q * D (β i)))) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inr i)))ᴴ * F * (sem s a).K (e.symm (Sum.inr i)) =
        ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i)))
    (hW : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (θ : Fin (sem s a).n → ℂ) (b : Fin (sem s a).n → Bool),
      (∀ j, 0 ≤ w j) ∧ (∀ j, ‖θ j‖ = 1) ∧
      ∑ j, (if b j then w j else 0) = 1 ∧ ∑ j, (if b j then 0 else w j) = 1 ∧
      ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j =
        ((w j : ℝ) : ℂ) • ((D (θ j) * wk (1 / 3) (b j))ᴴ * F * (D (θ j) * wk (1 / 3) (b j))))
    (hTc : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (u : Fin (sem s a).n → ℂ) (j0 : Fin (sem s a).n),
      (∀ j, (sem s a).next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j ρ, ad ((sem s a).K j) ρ = ((w j : ℝ) : ℂ) • ad (D (u j)) ρ)
    (hQc : ∀ s, ∃ (a : A s) (m m' : ℕ) (e : Fin (sem s a).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i, P i = D (γ i) ∨ P i = swapSides * D (γ i)) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inl i))) ρ = ((wS i : ℝ) : ℂ) • ad (D (α i) * Q * D (β i)) ρ) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inr i))) ρ = ((wM i : ℝ) : ℂ) • ad (P i) ρ))
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (s0 : S) :
    APFTarget.StrongTargetAsRuled (ltreeFragment A sem s0) (treeProcs s0) := by
  have hct : ∀ M : M2, APFTarget.ct M = Mᴴ := fun M => by ext i j; rfl
  have hrho : ∀ (t : PTree A sem s0) (σ : Mix), rhoOf (mixAct t σ) = APFProc.Trees.act t (rhoOf σ) := by
    intro t σ
    rw [rhoOf_mixAct t σ (fun v hv l => shares_of_gform _ (leafK_gform hG t l) v hv), act_leaves]
  refine ⟨{ n := 2
            ρ := APFBridge.rhoOf
            e := eff
            effects_pos := fun t => APFSib.Join.posContraction_eff t
            states_density := APFBridge.states_density
            meas_sum := fun m => eff_yesAt_sum m.2
            weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t }, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- item (vi): each process tree acts through the operators along its leaves
    intro (t : PTree A sem s0)
    refine ⟨leafN t, leafK t, ?_, fun (σ : Mix) => ?_⟩
    · simp only [hct]; exact leaves_sum_one t
    · show rhoOf (mixAct t σ) = ∑ l, leafK t l * rhoOf σ * APFTarget.ct (leafK t l)
      refine (hrho t σ).trans ?_
      rw [act_leaves]
      simp only [hct, ad]
  · intro E hE ε hε
    exact every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary q hq hT hR hQ E hE s0 ε hε
  · intro ρ hρ ε hε
    exact APFSib.StatePart.every_density_is_approached_by_the_matrix_of_a_mixture ρ hρ ε hε
  · intro k Es hEs hsum ε hε
    obtain ⟨⟨L⟩, hWk⟩ := labelled_trees_approach_a_family_meeting_the_tuple_laws_and_the_weak_law k q hq (1 / 3)
      (by norm_num) (by norm_num) hT hR hQ hW
    have hmem := APFOne.Core.tuple_laws_and_a_weak_reading_hold_every_POVM L (1 / 3) le_rfl (by norm_num)
      (by norm_num) hWk s0 Es (fun o => PCf_of_posContraction (Es o) (hEs o)) hsum
    obtain ⟨G, ⟨t, rfl⟩, hG⟩ := hmem (ε / 3) (by linarith)
    refine ⟨⟨k, t⟩, Equiv.refl _, fun o i j => ?_⟩
    have hij := small_entries (hG o) i j
    rw [Matrix.sub_apply] at hij
    exact ⟨lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans hij) (by linarith),
      lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans hij) (by linarith)⟩
  · -- KProcessUnitary: through the process trees' channels
    intro Q hQ ε hε
    have hQ' : Qᴴ * Q = 1 := by rw [← hct]; exact hQ
    obtain ⟨t, ht⟩ := APFProc.Trees.every_unitary_is_approached_by_a_process_tree q hq hTc hQc s0 Q hQ' (ε / 4)
      (by linarith)
    refine ⟨t, fun (σ : Mix) i j => ?_⟩
    have h2 := small_entries (ht (rhoOf σ) (small_rhoOf σ)) i j
    have hgoal : (mixAct t σ : Mix) = (treeProcs s0).act t σ := rfl
    show |(rhoOf ((treeProcs s0).act t σ) i j - (Q * rhoOf σ * APFTarget.ct Q) i j).re| < ε ∧
      |(rhoOf ((treeProcs s0).act t σ) i j - (Q * rhoOf σ * APFTarget.ct Q) i j).im| < ε
    rw [← hgoal, hrho t σ, hct]
    rw [Matrix.sub_apply] at h2
    exact ⟨lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans h2) (by linarith),
      lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h2) (by linarith)⟩


open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord APFOne.QuarterRaw
  APFSib.WeakGadget APFOne.WorldProc

/-- One over twice a raw number's weight, written through its two complex parts, is rational. -/
theorem inv_coin_rat (w : Num4) : ∃ r : ℚ, 1 / (2 * (Complex.normSq (APFBridge.cpart true w) +
    Complex.normSq (APFBridge.cpart false w))) = (r : ℝ) := by
  obtain ⟨z1, h1⟩ := cpart_gauss true w
  obtain ⟨z2, h2⟩ := cpart_gauss false w
  rw [h1, h2, normSq_gauss, normSq_gauss]
  exact ⟨1 / (2 * (((z1.re ^ 2 + z1.im ^ 2 : ℤ) : ℚ) + ((z2.re ^ 2 + z2.im ^ 2 : ℤ) : ℚ))), by push_cast; ring⟩

/-- The clean gadget's scale has a rational squared size. -/
theorem scale_gTotal_rat (s : Sit) : ∃ r : ℚ, Complex.normSq (scale (gTotal s)) = r := by
  rw [normSq_scale' _ (gTotal_pos s)]
  exact inv_coin_rat _

/-- So has the weak gadget's. -/
theorem scale_wTotal_rat (s : Sit) : ∃ r : ℚ, Complex.normSq (scale (wTotal s)) = r := by
  rw [normSq_scale' _ (wTotal_pos s)]
  exact inv_coin_rat _

/-- Each branch of a raw clean gadget is its scale times a Gaussian matrix the world's runs leave. -/
theorem gadgetRaw_gform {S' : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S')
    (hr : ∃ q : ℚ, Complex.normSq r = q) (j : Fin (gadgetRaw k l p w r s).n) :
    ∃ (lam : ℂ) (q : ℚ) (G : M2), Complex.normSq lam = q ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (gadgetRaw k l p w r s).K j = lam • G := by
  obtain ⟨q, hq⟩ := hr
  fin_cases j <;> exact ⟨r, q, _, hq, branchMap_gauss _ _ _ _, rfl⟩

/-- So is each branch of a raw x-reading. -/
theorem xreadRaw_gform {S' : Type} (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3)
    (w : Num4) (r : ℂ) (nxt : V3 → S') (hr : ∃ q : ℚ, Complex.normSq r = q)
    (j : Fin (xreadRaw k1 l1 k2 l2 p w r nxt).n) :
    ∃ (lam : ℂ) (q : ℚ) (G : M2), Complex.normSq lam = q ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧
      (xreadRaw k1 l1 k2 l2 p w r nxt).K j = lam • G := by
  obtain ⟨q, hq⟩ := hr
  fin_cases j <;> exact ⟨r, q, _, hq, branchMap_gauss _ _ _ _, rfl⟩

/-- And each branch of the quarter word's raw instrument, at every situation. -/
theorem quarterRaw_gform (s : Sit) (j : Fin (quarterRaw s).n) :
    ∃ (lam : ℂ) (q : ℚ) (G : M2), Complex.normSq lam = q ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (quarterRaw s).K j = lam • G := by
  obtain ⟨mm, hm⟩ := quarterRaw_K s
  have hx := Int.emod_two_eq_zero_or_one s.2.2.x
  have hy := Int.emod_two_eq_zero_or_one s.2.2.y
  refine ⟨scale 48 * Complex.I ^ mm j, 1 / 48, qwKtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) j, ?_,
    fun a b => qwKtab_gauss _ _ _ hx hy j a b, ?_⟩
  · rw [Complex.normSq_mul, normSq_scale' 48 (by norm_num), APFSib.WorldInst.normSq_I_pow]; push_cast; ring
  · rw [hm j, smul_smul]

open APFSib.WorldClosure APFBridge in
/-- The one world meets the far end as ruled. There are instruments at every situation whose operators and next
situations are exactly the world's clean gadget, x-reading, quarter word and weak gadget. At every situation s0, the
fragment of their labelled trees, with the process trees at s0 as its processes, each acting on a mixture number by
number, meets `StrongTargetAsRuled`. -/
theorem the_one_world_meets_the_far_end_as_ruled :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s) ∧
      ∀ s0 : Sit, APFTarget.StrongTargetAsRuled (APFSib.Measure.ltreeFragment (fun _ => Fin 4) sem s0)
        (treeProcs s0) := by
  refine ⟨fun s => ![
      ⟨(gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).n,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).K,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (gTotal_pos s))⟩,
      ⟨(xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).n,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).K,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).next,
        xread_complete _ _ _ _ _ _ _ _ (readCoin_fit s.2.1 s.2.2).1 (readCoin_fit s.2.1 s.2.2).2.1
          (normSq_scale 8 (by norm_num))⟩,
      ⟨(quarterRaw s).n, (quarterRaw s).K, (quarterRaw s).next, quarterRaw_sum s⟩,
      ⟨(gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).n,
        (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).K,
        (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (wTotal_pos s))⟩],
    fun s => (worldGadget_eq s).symm, fun s => (worldXread_eq s).symm, fun _ => rfl,
    fun s => (worldWeak_eq s).symm, fun s0 => ?_⟩

  refine far_end_as_ruled_of_the_shapes (2 / 3) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ s0
  · intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
      hfree (normSq_scale _ (gTotal_pos s))
    exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro s
    obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
    obtain ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩ := xread_reading_shape (s.2.1 + 1) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2
      (readCoin s.2.1 s.2.2) (scale 8) (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))
    exact ⟨1, v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩
  · intro s
    obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, h⟩ := quarterRaw_shape s
    exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, h⟩
  · intro s
    obtain ⟨w', θ, b, h1, h2, h3, h4, h5⟩ := world_weak_has_the_weak_shape s
    exact ⟨3, w', θ, b, h1, h2, h3, h4, h5⟩
  · intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
      hfree (normSq_scale _ (gTotal_pos s))
    exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, fun j ρ => ad_of_sandwich _ _ _ (h8 j) ρ⟩
  · intro s
    obtain ⟨m, m', e, Q, wS, α, β, wM, γ, P, h⟩ := quarterRaw_chan_shape s
    exact ⟨2, m, m', e, Q, wS, α, β, wM, γ, P, h⟩
  · intro s a j
    fin_cases a
    · exact gadgetRaw_gform (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2
        (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s (scale_gTotal_rat s) j
    · exact xreadRaw_gform (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
        (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
        (fun q => (s.1, s.2.1 + 1, q)) ⟨1 / 8, by rw [normSq_scale' 8 (by norm_num)]; push_cast; ring⟩ j
    · exact quarterRaw_gform s j
    · exact gadgetRaw_gform (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2
        (weakCoin s.2.1 s.2.2) (scale (wTotal s)) s (scale_wTotal_rat s) j

end APFOne.TreeMixThm
