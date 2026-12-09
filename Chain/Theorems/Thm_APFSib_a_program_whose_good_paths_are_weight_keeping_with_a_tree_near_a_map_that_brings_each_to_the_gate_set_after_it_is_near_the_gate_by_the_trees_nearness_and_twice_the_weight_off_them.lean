/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_program_whose_good_paths_are_weight_keeping_with_a_tree_near_a_map_that_brings_each_to_the_gate_set_after_it_is_near_the_gate_by_the_trees_nearness_and_twice_the_weight_off_them
title: A program whose good paths are weight-keeping, with a tree near a map that brings each to the gate set
 after it, is near the gate, by the trees' nearness and twice the weight off the good paths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 11:34 Pacific: "proceed", to this seat's line on item 5, nearness to CZ of the
 register with a carrier. It is the sum of the losses of this seat's plan of 09:17. Row 246 (chanS_of_form_then);
 the builder's row 232 (chanS, NearS, kronS, wtF, conj_rank_oneS, chanS_of_products, kronS_one, wt_cast,
 wt_nonneg).
status: PROVED, for any split of the four numbers into held and helpers, all instruments and every rule of
 meeting. It asks nothing of any world.
statement: in words.
 1. (wtF_unitary) A unitary keeps a vector's weight.
 2. (entry_le_wtF) Each entry of a vector beside its own conjugate is at most the vector's weight.
 3. (chanS_done) The channel of the tree that does nothing, from the helpers' start w, is the weight of w times
    the input.
 4. (a_program_with_trees_near_the_undoing_after_its_good_paths_is_near_the_gate) P is a program with a form at
    s whose every path is a map fa on the held beside a map fb on the helpers. Some paths are good: on each, fa
    keeps every vector's weight, and there is a map E with E after fa the gate g. After each good path a tree
    δ1-near its E is set, and after every other path nothing. The paths together keep the weight of every vector
    beside every vector, and the good paths keep at least 1 - lam of it. Then P with those trees is
    (δ1 + 2 lam)-near g, on rank-one inputs from every start of the helpers.
note: The two losses are the trees' nearness and the weight off the good paths; the second is counted twice, once
 for what the other paths put in and once for what the good paths fall short by. Nothing here names a world or a
 program. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_program_with_trees_set_after_its_paths_has_for_its_channel_the_sum_over_its_paths_of_the_trees_channels_and_product_leaves_and_ends_from_theirs

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.ResRetry APFOne.Chain APFOne.Split
  APFOne.SplitThm APFSib.Fragment APFSib.HelperProg APFSib.OneTry APFSib.TryPaths APFSib.AfterProgThm

namespace APFSib.LossSumThm

/-- A unitary keeps a vector's weight. -/
theorem wtF_unitary {X : Type} [Fintype X] [DecidableEq X] (Q : Matrix X X ℂ) (hQ : Qᴴ * Q = 1) (v : X → ℂ) :
    wtF (Q *ᵥ v) = wtF v := by
  have e : ∀ u : X → ℂ, ((wtF u : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    rw [wt_cast]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl (fun z _ => mul_comm _ _)
  apply Complex.ofReal_injective
  rw [e, e, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]

/-- Each entry of a vector beside its own conjugate is at most the vector's weight. -/
theorem entry_le_wtF {X : Type} [Fintype X] (a : X → ℂ) (i j : X) : ‖vecMulVec a (star a) i j‖ ≤ wtF a := by
  have hi : ‖a i‖ ^ 2 ≤ wtF a := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (fun z _ => Complex.normSq_nonneg (a z)) (Finset.mem_univ i)
  have hj : ‖a j‖ ^ 2 ≤ wtF a := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (fun z _ => Complex.normSq_nonneg (a z)) (Finset.mem_univ j)
  rw [Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖a j‖), norm_nonneg (a i), norm_nonneg (a j)]

/-- The channel of the tree that does nothing. -/
theorem chanS_done {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {J : Type}
    {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J} (σ : W4 ≃ X × Y) (e : J) (w : Y → ℂ)
    (ρ : Matrix X X ℂ) :
    chanS σ (TreeM.done (B := Bt) (isem := isem) e) w ρ = ((wtF w : ℝ) : ℂ) • ρ := by
  rw [chanS_of_products σ (TreeM.done e) (fun _ => 1) (fun _ => 1)
    (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact (kronS_one σ).symm)]
  simp only [Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  exact Fin.sum_univ_one (fun _ => ((wtF w : ℝ) : ℂ) • ρ)

/-- **A program with trees near the undoing set after its good paths is near the gate.** -/
theorem a_program_with_trees_near_the_undoing_after_its_good_paths_is_near_the_gate
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type}
    (σ : W4 ≃ X × Y) (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι]
    (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ) (h : WFormAt P s ι tag endS K)
    (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (fa : ι → Matrix X X ℂ) (fb : ι → Matrix Y Y ℂ)
    (hK : ∀ p, K p = kronS σ (fa p) (fb p)) (g : Matrix X X ℂ) (hg : gᴴ * g = 1)
    (good : ι → Prop) [DecidablePred good] (E : ι → Matrix X X ℂ)
    (hE : ∀ p, good p → (fa p)ᴴ * fa p = 1 ∧ E p * fa p = g) (δ1 lam : ℝ) (hδ1 : 0 ≤ δ1)
    (hnear : ∀ p, good p → NearS σ δ1 (k (tag p) (endS p)) (E p))
    (hbad : ∀ p, ¬ good p → k (tag p) (endS p) = TreeM.done (endS p))
    (htot : ∀ (w : Y → ℂ) (v : X → ℂ), ∑ p, wtF (fb p *ᵥ w) * wtF (fa p *ᵥ v) = wtF w * wtF v)
    (hgood : ∀ (w : Y → ℂ) (v : X → ℂ), (1 - lam) * (wtF w * wtF v) ≤
      ∑ p, if good p then wtF (fb p *ᵥ w) * wtF (fa p *ᵥ v) else 0) :
    NearS σ (δ1 + 2 * lam) (P k s) g := by
  intro w v i j
  have hfa : ∀ p, good p → wtF (fa p *ᵥ v) = wtF v := fun p hp => wtF_unitary (fa p) (hE p hp).1 v
  have hM : g * vecMulVec v (star v) * gᴴ = vecMulVec (g *ᵥ v) (star (g *ᵥ v)) := conj_rank_oneS g v
  have hMij : ‖(g * vecMulVec v (star v) * gᴴ) i j‖ ≤ wtF v := by
    rw [hM, ← wtF_unitary g hg v]
    exact entry_le_wtF _ i j
  rw [chanS_of_form_then σ P s ι tag endS K h k fa fb hK w (vecMulVec v (star v))]
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = fun p => wtF (fb p *ᵥ w) * wtF (fa p *ᵥ v) := ⟨_, rfl⟩
  obtain ⟨cR, hcR⟩ : ∃ cR : ι → ℝ, cR = fun p => if good p then wtF (fb p *ᵥ w) else 0 := ⟨_, rfl⟩
  have ha0 : ∀ p, 0 ≤ a p := fun p => by
    rw [ha]
    exact mul_nonneg (wt_nonneg _) (wt_nonneg _)
  have htot' : ∑ p, a p = wtF w * wtF v := by
    rw [ha]
    exact htot w v
  have hGle : ∑ p, (if good p then a p else 0) ≤ wtF w * wtF v := by
    rw [← htot']
    refine Finset.sum_le_sum (fun p _ => ?_)
    by_cases hp : good p
    · rw [if_pos hp]
    · rw [if_neg hp]
      exact ha0 p
  have hGge : (1 - lam) * (wtF w * wtF v) ≤ ∑ p, (if good p then a p else 0) := by
    rw [ha]
    exact hgood w v
  have hGeq : ∑ p, (if good p then a p else 0) = (∑ p, cR p) * wtF v := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : good p
    · rw [if_pos hp, ha, hcR]
      simp only [if_pos hp]
      rw [hfa p hp]
    · rw [if_neg hp, hcR]
      simp only [if_neg hp]
      rw [zero_mul]
  have hper : ∀ p, ‖(chanS σ (k (tag p) (endS p)) (fb p *ᵥ w) (fa p * vecMulVec v (star v) * (fa p)ᴴ) -
      ((cR p : ℝ) : ℂ) • (g * vecMulVec v (star v) * gᴴ)) i j‖ ≤ (if good p then δ1 else 1) * a p := by
    intro p
    by_cases hp : good p
    · have hn := hnear p hp (fb p *ᵥ w) (fa p *ᵥ v) i j
      have e1 : E p *ᵥ (fa p *ᵥ v) = g *ᵥ v := by
        rw [Matrix.mulVec_mulVec, (hE p hp).2]
      rw [conj_rank_oneS (E p) (fa p *ᵥ v), e1, ← hM] at hn
      rw [if_pos hp, hcR, ha]
      simp only [if_pos hp]
      rw [conj_rank_oneS (fa p) v]
      calc _ ≤ δ1 * wtF (fb p *ᵥ w) * wtF (fa p *ᵥ v) := hn
        _ = δ1 * (wtF (fb p *ᵥ w) * wtF (fa p *ᵥ v)) := by ring
    · rw [if_neg hp, hcR, ha]
      simp only [if_neg hp]
      rw [hbad p hp, chanS_done, Complex.ofReal_zero, zero_smul, sub_zero, one_mul, conj_rank_oneS (fa p) v,
        Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (entry_le_wtF _ i j) (wt_nonneg _)
  have hid : (∑ p, chanS σ (k (tag p) (endS p)) (fb p *ᵥ w) (fa p * vecMulVec v (star v) * (fa p)ᴴ)) -
      ((wtF w : ℝ) : ℂ) • (g * vecMulVec v (star v) * gᴴ) =
      (∑ p, (chanS σ (k (tag p) (endS p)) (fb p *ᵥ w) (fa p * vecMulVec v (star v) * (fa p)ᴴ) -
        ((cR p : ℝ) : ℂ) • (g * vecMulVec v (star v) * gᴴ))) +
      (((∑ p, cR p : ℝ) : ℂ) - ((wtF w : ℝ) : ℂ)) • (g * vecMulVec v (star v) * gᴴ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, Complex.ofReal_sum, sub_smul]
    abel
  rw [hid, Matrix.add_apply, Matrix.sum_apply]
  have b1 : ‖∑ p, (chanS σ (k (tag p) (endS p)) (fb p *ᵥ w) (fa p * vecMulVec v (star v) * (fa p)ᴴ) -
      ((cR p : ℝ) : ℂ) • (g * vecMulVec v (star v) * gᴴ)) i j‖ ≤ ∑ p, (if good p then δ1 else 1) * a p :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => hper p))
  have hpt : ∀ p, (if good p then δ1 else 1) * a p =
      δ1 * (if good p then a p else 0) + (a p - (if good p then a p else 0)) := fun p => by
    by_cases hp : good p
    · simp only [if_pos hp]
      ring
    · simp only [if_neg hp]
      ring
  have b3 : ∑ p, (if good p then δ1 else 1) * a p =
      δ1 * (∑ p, (if good p then a p else 0)) + (wtF w * wtF v - ∑ p, (if good p then a p else 0)) := by
    rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, htot']
  have b2 : ‖((((∑ p, cR p : ℝ) : ℂ) - ((wtF w : ℝ) : ℂ)) • (g * vecMulVec v (star v) * gᴴ)) i j‖ ≤
      wtF w * wtF v - ∑ p, (if good p then a p else 0) := by
    rw [Matrix.smul_apply, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |∑ p, cR p - wtF w| * ‖(g * vecMulVec v (star v) * gᴴ) i j‖
        ≤ |∑ p, cR p - wtF w| * wtF v := mul_le_mul_of_nonneg_left hMij (abs_nonneg _)
      _ = |(∑ p, cR p) * wtF v - wtF w * wtF v| := by
          rw [← sub_mul, abs_mul, abs_of_nonneg (wt_nonneg v)]
      _ = wtF w * wtF v - ∑ p, (if good p then a p else 0) := by
          rw [← hGeq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hGle)]
  have hfin := (norm_add_le _ _).trans (add_le_add b1 b2)
  rw [b3] at hfin
  have hG1 : δ1 * (∑ p, (if good p then a p else 0)) ≤ δ1 * (wtF w * wtF v) :=
    mul_le_mul_of_nonneg_left hGle hδ1
  linarith

end APFSib.LossSumThm
