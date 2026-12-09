/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 324, 2026-12-01; not gated, not reviewed)
name: APFOne_for_any_split_of_the_four_numbers_trees_near_each_gate_with_product_leaves_chain_and_for_three_held_and_one_helper_every_product_of_gates_is_approached_on_rank_eight
title: For any split of the four numbers, trees near each gate with product leaves chain; and for three held and one
 helper, every product of gates is approached on rank eight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 08:09 Pacific: "Proceed". Sib's scoping NOTE of 2026-11-30 21:11,
 item 4 ("three numbers held and one helper: the channel, nearness and the chaining"); her MSG_330, ask 3; this
 seat's MSG_332 (the form: leaves a map on the three held beside a map on the helper). Pass 311 (row 193), whose
 proofs are carried here from the split two and two to any split. Sib's process trees and their lemmas
 (leaf_graftM, sum_graftM, leaves_sum_oneM) and her forms (WFormAt, row 221). This pass's Def.
status: THEOREMS, for any instruments on the four numbers whose branches sum to one. The gate hypotheses of the
 closure are hypotheses, not discharged here.
statement: X is the corners of the numbers held, Y those of the helpers, σ the split.
 1. (sum_split, kronS_mul, kronS_one, kronS_resIn, readOut_resInS, leaf_applyS, wt_cast, wt_nonneg) The algebra of
    product maps under a split.
 2. (chanS_of_products, chanS_graft) A tree with product leaves A ⊗ B acts on the held from the helpers' start w as
    the sum of |B w|² · A ρ Aᴴ; a graft acts as its trees in turn.
 3. (conj_rank_oneS, kronS_mulVec, dot_kronvecS, weights_totalS) Where every instrument is complete, those weights
    total |w|² · |v|².
 4. (entry_le_oneS, conj_entry_boundS, near_graftS, near_monoS) Nearness adds along a graft as (card X)² δ₁ + δ₂,
    the second map unitary.
 5. (done_productS, done_nearS, graft_productS, chain_closureS) Over the monoid a family of unitary gates generates:
    given each gate near from every situation where Inv holds, by trees with product leaves that end where it
    holds, so is each product.
 6. (chanS_lin, conj_linS, polarS, wt_add_le, wt_single, wt_smul, single_rank_oneS, near_unitS, near_rhoS)
    Nearness on rank-one inputs gives 4 δ on every matrix unit, and 4 δ Σ ‖ρ a b‖ on every ρ.
 7. (chanS_of_form, product_of_form, ends_of_form) For a program with a form (row 221), the tree it builds with
    nothing after: its channel is the sum over the form's paths; its leaves are products where the paths' maps are;
    it ends where the paths' ends do.
 8. (card_W8, near_graft_three, onWay4_three) For three held and helper 3: nearness adds as 64 δ₁ + δ₂, and a map on
    helper 3 alone is the product of one on the three held and that map.
 9. (the_three_held_and_one_helper) Given a family of unitary gates on the three held, each near from every
    situation where Inv holds by trees with product leaves (three held beside helper 3) ending where Inv holds:
    for every product Q of gates, every ε > 0 and every s where Inv holds, a tree from s with product leaves, ending
    where Inv holds, whose channel on the three held from every start w of helper 3 is at most ε |w|² Σ ‖ρ a b‖ from
    |w|² Q ρ Qᴴ, entry by entry, on every ρ.
note: It is item 4 of Sib's scoping table. The gates for the steered turn, and their nearness, are items 2, 3, 5
 and 6, not here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AnySplitOfTheFourNumbersIntoTheHeldAndTheHelpersItsProductMapsChannelFromAnyStartOfTheHelpersProductLeavesNearnessAndTheSplitThreeAndOne
import Theorems.Thm_APFOne_trees_near_each_gate_from_every_start_of_the_helpers_give_for_every_unitary_on_the_two_carriers_a_tree_whose_carriers_channel_is_near_it_on_every_matrix_unit

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.ResRetry APFOne.Chain APFOne.Split
  APFSib.Fragment APFSib.HelperProg APFSib.OneTry

namespace APFOne.SplitThm
open APFSib.ResWorldThm APFSib.ResRetryThm APFOne.ChainThm

theorem sum_split {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y) (F : W4 → ℂ) (G : X → Y → ℂ)
    (h : ∀ r, F r = G (σ r).1 (σ r).2) : ∑ r, F r = ∑ x, ∑ y, G x y := by
  rw [Fintype.sum_equiv σ F (fun z => G z.1 z.2) h, Fintype.sum_prod_type]

theorem kronS_mul {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y) (A1 A2 : Matrix X X ℂ)
    (B1 B2 : Matrix Y Y ℂ) : kronS σ A1 B1 * kronS σ A2 B2 = kronS σ (A1 * A2) (B1 * B2) := by
  ext p q
  simp only [Matrix.mul_apply, kronS, Matrix.of_apply]
  rw [sum_split σ _ (fun x y => A1 (σ p).1 x * B1 (σ p).2 y * (A2 x (σ q).1 * B2 y (σ q).2)) (fun r => rfl),
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))

theorem kronS_one {X Y : Type} [DecidableEq X] [DecidableEq Y] (σ : W4 ≃ X × Y) :
    kronS σ (1 : Matrix X X ℂ) (1 : Matrix Y Y ℂ) = 1 := by
  ext p q
  simp only [kronS, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · have h' : σ p ≠ σ q := fun e => h (σ.injective e)
    by_cases h1 : (σ p).1 = (σ q).1
    · have h2 : (σ p).2 ≠ (σ q).2 := fun e => h' (Prod.ext h1 e)
      simp [h, h1, h2]
    · simp [h, h1]

theorem kronS_resIn {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (σ : W4 ≃ X × Y) (A : Matrix X X ℂ)
    (B : Matrix Y Y ℂ) (w : Y → ℂ) : kronS σ A B * resInS σ w = resInS σ (B *ᵥ w) * A := by
  ext p x
  simp only [Matrix.mul_apply, kronS, resInS, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [sum_split σ _ (fun x' y => A (σ p).1 x' * B (σ p).2 y * (if x' = x then w y else 0)) (fun r => rfl)]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun y _ => by ring)

theorem readOut_resInS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    (w : Y → ℂ) (y : Y) : readOutS σ y * resInS σ w = w y • (1 : Matrix X X ℂ) := by
  ext x x'
  simp only [Matrix.mul_apply, readOutS, resInS, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [sum_split σ _ (fun x'' y'' => (if (x'', y'') = (x, y) then 1 else 0) * (if x'' = x' then w y'' else 0))
    (fun r => by simp only [Prod.mk.eta])]
  simp only [Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
  by_cases h : x = x' <;> simp [h]

theorem leaf_applyS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (w : Y → ℂ) (y : Y) :
    readOutS σ y * kronS σ A B * resInS σ w = (B *ᵥ w) y • A := by
  rw [Matrix.mul_assoc, kronS_resIn, ← Matrix.mul_assoc, readOut_resInS, Matrix.smul_mul, Matrix.one_mul]

theorem wt_cast {Z : Type} [Fintype Z] (u : Z → ℂ) : ((wtF u : ℝ) : ℂ) = ∑ z, u z * star (u z) := by
  simp only [wtF, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Complex.star_def, Complex.mul_conj]

theorem wt_nonneg {Z : Type} [Fintype Z] (u : Z → ℂ) : 0 ≤ wtF u :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem chanS_of_products {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (σ : W4 ≃ X × Y) {s : J} (t : TreeM Bt isem s) (fa : Fin (leafNM t) → Matrix X X ℂ)
    (fb : Fin (leafNM t) → Matrix Y Y ℂ) (hp : ∀ l, leafKM t l = kronS σ (fa l) (fb l)) (w : Y → ℂ)
    (ρ : Matrix X X ℂ) : chanS σ t w ρ = ∑ l, ((wtF (fb l *ᵥ w) : ℝ) : ℂ) • (fa l * ρ * (fa l)ᴴ) := by
  unfold chanS
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [hp, leaf_applyS, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul, wt_cast,
    Finset.sum_smul]
  exact Finset.sum_congr rfl (fun h _ => by rw [mul_comm])

theorem chanS_graft {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (σ : W4 ≃ X × Y) {s : J} (t : TreeM Bt isem s) (k : ∀ s', TreeM Bt isem s') (fa : Fin (leafNM t) → Matrix X X ℂ)
    (fb : Fin (leafNM t) → Matrix Y Y ℂ) (hp : ∀ l, leafKM t l = kronS σ (fa l) (fb l)) (w : Y → ℂ)
    (ρ : Matrix X X ℂ) :
    chanS σ (graftM t k) w ρ = ∑ l, chanS σ (k (leafEndM t l)) (fb l *ᵥ w) (fa l * ρ * (fa l)ᴴ) := by
  unfold chanS
  rw [Fintype.sum_prod_type]
  rw [sum_graftM t k (fun L => ∑ y, (readOutS σ y * L * resInS σ w) * ρ * (readOutS σ y * L * resInS σ w)ᴴ)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l2 _ => Finset.sum_congr rfl (fun y _ => ?_))
  have e : readOutS σ y * (leafKM (k (leafEndM t l)) l2 * leafKM t l) * resInS σ w =
      readOutS σ y * leafKM (k (leafEndM t l)) l2 * resInS σ (fb l *ᵥ w) * fa l := by
    rw [hp l, Matrix.mul_assoc, Matrix.mul_assoc, kronS_resIn]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem conj_rank_oneS {X : Type} [Fintype X] (A : Matrix X X ℂ) (v : X → ℂ) :
    A * vecMulVec v (star v) * Aᴴ = vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem kronS_mulVec {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y) (A : Matrix X X ℂ)
    (B : Matrix Y Y ℂ) (v : X → ℂ) (w : Y → ℂ) :
    kronS σ A B *ᵥ (fun p : W4 => v (σ p).1 * w (σ p).2) = fun p => (A *ᵥ v) (σ p).1 * (B *ᵥ w) (σ p).2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, kronS, Matrix.of_apply]
  rw [sum_split σ _ (fun x y => A (σ p).1 x * B (σ p).2 y * (v x * w y)) (fun r => rfl), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem dot_kronvecS {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y) (a : X → ℂ) (b : Y → ℂ) :
    star (fun p : W4 => a (σ p).1 * b (σ p).2) ⬝ᵥ (fun p : W4 => a (σ p).1 * b (σ p).2) =
      ((wtF a : ℝ) : ℂ) * ((wtF b : ℝ) : ℂ) := by
  rw [wt_cast, wt_cast, Finset.sum_mul_sum]
  simp only [dotProduct, Pi.star_apply, star_mul']
  rw [sum_split σ _ (fun x y => star (a x) * star (b y) * (a x * b y)) (fun r => rfl)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem weights_totalS {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y)
    (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J} (t : TreeM Bt isem s)
    (fa : Fin (leafNM t) → Matrix X X ℂ) (fb : Fin (leafNM t) → Matrix Y Y ℂ)
    (hp : ∀ l, leafKM t l = kronS σ (fa l) (fb l)) (v : X → ℂ) (w : Y → ℂ) :
    ∑ l, wtF (fb l *ᵥ w) * wtF (fa l *ᵥ v) = wtF w * wtF v := by
  have hsum := leaves_sum_oneM hc t
  have key : ∀ l, star (fun p : W4 => v (σ p).1 * w (σ p).2) ⬝ᵥ
      (((leafKM t l)ᴴ * leafKM t l) *ᵥ (fun p : W4 => v (σ p).1 * w (σ p).2)) =
      (((wtF (fb l *ᵥ w) * wtF (fa l *ᵥ v) : ℝ)) : ℂ) := by
    intro l
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hp l, kronS_mulVec, dot_kronvecS]
    push_cast
    ring
  have total : ∑ l, star (fun p : W4 => v (σ p).1 * w (σ p).2) ⬝ᵥ
      (((leafKM t l)ᴴ * leafKM t l) *ᵥ (fun p : W4 => v (σ p).1 * w (σ p).2)) =
      star (fun p : W4 => v (σ p).1 * w (σ p).2) ⬝ᵥ (fun p : W4 => v (σ p).1 * w (σ p).2) := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  rw [dot_kronvecS] at total
  simp only [key] at total
  exact Complex.ofReal_injective (by push_cast at total ⊢; rw [total]; ring)

theorem entry_le_oneS {X : Type} [Fintype X] [DecidableEq X] (g : Matrix X X ℂ) (hg : gᴴ * g = 1) (i k : X) :
    ‖g i k‖ ≤ 1 := by
  have h := congrFun (congrFun hg k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hs : ∑ i', Complex.normSq (g i' k) = 1 := by
    apply Complex.ofReal_injective
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self, Matrix.conjTranspose_apply, Complex.star_def]
  have h1 : Complex.normSq (g i k) ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i' _ => Complex.normSq_nonneg (g i' k)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (g i k)]

theorem conj_entry_boundS {X : Type} [Fintype X] [DecidableEq X] (g E : Matrix X X ℂ) (hg : gᴴ * g = 1) (c : ℝ)
    (hE : ∀ i j, ‖E i j‖ ≤ c) (i j : X) : ‖(g * E * gᴴ) i j‖ ≤ (Fintype.card X : ℝ) ^ 2 * c := by
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hE i j)
  have row : ∀ m, ‖(g * E) i m‖ ≤ (Fintype.card X : ℝ) * c := by
    intro m
    rw [Matrix.mul_apply]
    calc ‖∑ k, g i k * E k m‖ ≤ ∑ k, ‖g i k * E k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : X, c := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_mul]
          calc ‖g i k‖ * ‖E k m‖ ≤ 1 * c :=
                mul_le_mul (entry_le_oneS g hg i k) (hE k m) (norm_nonneg _) zero_le_one
            _ = c := one_mul c
      _ = (Fintype.card X : ℝ) * c := by simp
  rw [Matrix.mul_apply]
  calc ‖∑ m, (g * E) i m * gᴴ m j‖ ≤ ∑ m, ‖(g * E) i m * gᴴ m j‖ := norm_sum_le _ _
    _ ≤ ∑ _m : X, (Fintype.card X : ℝ) * c := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
        calc ‖(g * E) i m‖ * ‖g j m‖ ≤ ((Fintype.card X : ℝ) * c) * 1 :=
              mul_le_mul (row m) (entry_le_oneS g hg j m) (norm_nonneg _) (by positivity)
          _ = (Fintype.card X : ℝ) * c := mul_one _
    _ = (Fintype.card X : ℝ) ^ 2 * c := by simp; ring


theorem near_graftS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J} (t : TreeM Bt isem s)
    (k : ∀ s', TreeM Bt isem s') (fa : Fin (leafNM t) → Matrix X X ℂ) (fb : Fin (leafNM t) → Matrix Y Y ℂ)
    (hp : ∀ l, leafKM t l = kronS σ (fa l) (fb l)) (g1 g2 : Matrix X X ℂ) (hg2 : g2ᴴ * g2 = 1) (δ1 δ2 : ℝ)
    (h1 : NearS σ δ1 t g1) (h2 : ∀ l, NearS σ δ2 (k (leafEndM t l)) g2) :
    NearS σ ((Fintype.card X : ℝ) ^ 2 * δ1 + δ2) (graftM t k) (g2 * g1) := by
  intro w v i j
  have hDb : ∀ l, ‖(chanS σ (k (leafEndM t l)) (fb l *ᵥ w) (fa l * vecMulVec v (star v) * (fa l)ᴴ) -
      ((wtF (fb l *ᵥ w) : ℝ) : ℂ) • (g2 * (fa l * vecMulVec v (star v) * (fa l)ᴴ) * g2ᴴ)) i j‖ ≤
      δ2 * wtF (fb l *ᵥ w) * wtF (fa l *ᵥ v) := by
    intro l
    rw [conj_rank_oneS]
    exact h2 l _ _ i j
  have ident : chanS σ (graftM t k) w (vecMulVec v (star v)) -
      ((wtF w : ℝ) : ℂ) • ((g2 * g1) * vecMulVec v (star v) * (g2 * g1)ᴴ) =
      (∑ l, (chanS σ (k (leafEndM t l)) (fb l *ᵥ w) (fa l * vecMulVec v (star v) * (fa l)ᴴ) -
        ((wtF (fb l *ᵥ w) : ℝ) : ℂ) • (g2 * (fa l * vecMulVec v (star v) * (fa l)ᴴ) * g2ᴴ))) +
      g2 * (chanS σ t w (vecMulVec v (star v)) - ((wtF w : ℝ) : ℂ) • (g1 * vecMulVec v (star v) * g1ᴴ)) *
        g2ᴴ := by
    rw [chanS_graft σ t k fa fb hp, chanS_of_products σ t fa fb hp]
    simp only [Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    abel
  rw [ident, Matrix.add_apply, Matrix.sum_apply]
  have hE := conj_entry_boundS g2 _ hg2 (δ1 * wtF w * wtF v) (h1 w v) i j
  have hW := weights_totalS σ hc t fa fb hp v w
  calc _ ≤ ‖∑ l, (chanS σ (k (leafEndM t l)) (fb l *ᵥ w) (fa l * vecMulVec v (star v) * (fa l)ᴴ) -
        ((wtF (fb l *ᵥ w) : ℝ) : ℂ) • (g2 * (fa l * vecMulVec v (star v) * (fa l)ᴴ) * g2ᴴ)) i j‖ +
        ‖(g2 * (chanS σ t w (vecMulVec v (star v)) - ((wtF w : ℝ) : ℂ) • (g1 * vecMulVec v (star v) * g1ᴴ)) *
          g2ᴴ) i j‖ := norm_add_le _ _
    _ ≤ ∑ l, δ2 * wtF (fb l *ᵥ w) * wtF (fa l *ᵥ v) +
        (Fintype.card X : ℝ) ^ 2 * (δ1 * wtF w * wtF v) :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => hDb l))) hE
    _ = ((Fintype.card X : ℝ) ^ 2 * δ1 + δ2) * wtF w * wtF v := by
        simp only [mul_assoc]
        rw [← Finset.mul_sum, hW]
        ring

theorem done_productS {X Y : Type} [DecidableEq X] [DecidableEq Y] (σ : W4 ≃ X × Y) (s : J) :
    ProductLeavesS σ (TreeM.done (B := Bt) (isem := isem) s) :=
  fun _ => ⟨1, 1, by show (1 : Matrix W4 W4 ℂ) = _; exact (kronS_one σ).symm⟩

theorem done_nearS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    (s : J) (δ : ℝ) (hδ : 0 ≤ δ) : NearS σ δ (TreeM.done (B := Bt) (isem := isem) s) 1 := by
  intro w v i j
  rw [chanS_of_products σ (TreeM.done s) (fun _ => 1) (fun _ => 1)
    (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact (kronS_one σ).symm)]
  simp only [Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have e : ∑ _x : Fin (leafNM (TreeM.done (B := Bt) (isem := isem) s)),
      ((wtF w : ℝ) : ℂ) • vecMulVec v (star v) = ((wtF w : ℝ) : ℂ) • vecMulVec v (star v) :=
    Fin.sum_univ_one _
  rw [e, sub_self, Matrix.zero_apply, norm_zero]
  exact mul_nonneg (mul_nonneg hδ (wt_nonneg w)) (wt_nonneg v)

theorem graft_productS {X Y : Type} [Fintype X] [Fintype Y] (σ : W4 ≃ X × Y) {s : J} (t : TreeM Bt isem s)
    (k : ∀ s', TreeM Bt isem s') (ht : ProductLeavesS σ t) (hk : ∀ l, ProductLeavesS σ (k (leafEndM t l))) :
    ProductLeavesS σ (graftM t k) := by
  intro l
  obtain ⟨s', l2, A0, ⟨l1, hA0, he⟩, hl⟩ := leaf_graftM t k l
  subst he
  obtain ⟨A1, B1, h1⟩ := ht l1
  obtain ⟨A2, B2, h2⟩ := hk l1 l2
  exact ⟨A2 * A1, B2 * B1, by rw [hl, h2, ← hA0, h1, kronS_mul]⟩

theorem near_monoS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    {s : J} (t : TreeM Bt isem s) (g : Matrix X X ℂ) (δ δ' : ℝ) (h : NearS σ δ t g) (hle : δ ≤ δ') :
    NearS σ δ' t g := by
  intro w v i j
  exact (h w v i j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (wt_nonneg w))
    (wt_nonneg v))

theorem chain_closureS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) (Inv : J → Prop) (Fam : Set (Matrix X X ℂ))
    (hgate : ∀ g ∈ Fam, gᴴ * g = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s →
      ∃ t : TreeM Bt isem s, ProductLeavesS σ t ∧ EndsIn Inv t ∧ NearS σ δ t g) :
    ∀ Q ∈ Submonoid.closure Fam, Qᴴ * Q = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s →
      ∃ t : TreeM Bt isem s, ProductLeavesS σ t ∧ EndsIn Inv t ∧ NearS σ δ t Q := by
  intro Q hQ
  induction hQ using Submonoid.closure_induction with
  | mem g hg => exact hgate g hg
  | one => exact ⟨by simp, fun δ hδ s hs => ⟨.done s, done_productS σ s, fun _ => hs, done_nearS σ s δ hδ.le⟩⟩
  | mul x y _ _ hx hy =>
    refine ⟨?_, fun δ hδ s hs => ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hx.1, Matrix.one_mul, hy.1]
    · have hcard : (0 : ℝ) < (Fintype.card X : ℝ) ^ 2 + 1 := by positivity
      obtain ⟨t, htp, hte, htn⟩ := hy.2 (δ / (2 * ((Fintype.card X : ℝ) ^ 2 + 1))) (by positivity) s hs
      have hk : ∀ s' : J, ∃ u : TreeM Bt isem s', Inv s' →
          ProductLeavesS σ u ∧ EndsIn Inv u ∧ NearS σ (δ / 2) u x := by
        intro s'
        by_cases hs' : Inv s'
        · obtain ⟨u, hu⟩ := hx.2 (δ / 2) (by positivity) s' hs'
          exact ⟨u, fun _ => hu⟩
        · exact ⟨.done s', fun h => absurd h hs'⟩
      choose k hk using hk
      choose fa fb hp using htp
      refine ⟨graftM t k, graft_productS σ t k (fun l => ⟨fa l, fb l, hp l⟩) (fun l => (hk _ (hte l)).1),
        graft_ends Inv t k (fun l => (hk _ (hte l)).2.1), ?_⟩
      have h := near_graftS σ hc t k fa fb hp y x hx.1 _ (δ / 2) htn (fun l => (hk _ (hte l)).2.2)
      refine near_monoS σ _ _ _ _ h ?_
      have e : (Fintype.card X : ℝ) ^ 2 * (δ / (2 * ((Fintype.card X : ℝ) ^ 2 + 1))) ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith


theorem chanS_lin {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    {ι' : Type} [Fintype ι'] {s : J} (t : TreeM Bt isem s) (w : Y → ℂ) (a : ι' → ℂ) (ρ : ι' → Matrix X X ℂ) :
    chanS σ t w (∑ k, a k • ρ k) = ∑ k, a k • chanS σ t w (ρ k) := by
  unfold chanS
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_comm

theorem conj_linS {X : Type} [Fintype X] {ι' : Type} [Fintype ι'] (Q : Matrix X X ℂ) (a : ι' → ℂ)
    (ρ : ι' → Matrix X X ℂ) : Q * (∑ k, a k • ρ k) * Qᴴ = ∑ k, a k • (Q * ρ k * Qᴴ) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem polarS {X : Type} (x y : X → ℂ) :
    vecMulVec x (star y) = ∑ k : Fin 4, ((1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k) •
      vecMulVec (x + ![1, Complex.I, -1, -Complex.I] k • y) (star (x + ![1, Complex.I, -1, -Complex.I] k • y)) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    Pi.star_apply, star_add, star_mul', smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_neg,
    map_one, Complex.conj_I]
  linear_combination (1 / 2 * (x p * (starRingEnd ℂ) (y q) - y p * (starRingEnd ℂ) (x q))) * Complex.I_sq

theorem wt_add_le {X : Type} [Fintype X] (a b : X → ℂ) : wtF (a + b) ≤ 2 * wtF a + 2 * wtF b := by
  unfold wtF
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun h _ => ?_)
  have e1 := Complex.normSq_add (a h) (b h)
  have e2 := Complex.normSq_sub (a h) (b h)
  have e3 := Complex.normSq_nonneg (a h - b h)
  simp only [Pi.add_apply]
  linarith

theorem wt_single {X : Type} [Fintype X] [DecidableEq X] (j : X) : wtF (Pi.single j (1 : ℂ)) = 1 := by
  unfold wtF
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

theorem wt_smul {X : Type} [Fintype X] (c : ℂ) (u : X → ℂ) : wtF (c • u) = Complex.normSq c * wtF u := by
  unfold wtF
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun h _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul])

theorem single_rank_oneS {X : Type} [DecidableEq X] (j l : X) :
    Matrix.single j l (1 : ℂ) = vecMulVec (Pi.single j 1) (star (Pi.single l 1)) := by
  ext a b
  simp only [Matrix.single_apply, vecMulVec_apply, Pi.single_apply, Pi.star_apply]
  by_cases ha : a = j <;> by_cases hb : b = l <;> simp_all [eq_comm]

theorem near_unitS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    {s : J} (t : TreeM Bt isem s) (Q : Matrix X X ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearS σ δ t Q)
    (w : Y → ℂ) (j l i i' : X) :
    ‖(chanS σ t w (Matrix.single j l 1) - ((wtF w : ℝ) : ℂ) • (Q * Matrix.single j l 1 * Qᴴ) :
      Matrix X X ℂ) i i'‖ ≤ 4 * δ * wtF w := by
  have key : chanS σ t w (Matrix.single j l 1) - ((wtF w : ℝ) : ℂ) • (Q * Matrix.single j l 1 * Qᴴ) =
      ∑ k : Fin 4, ((1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k) •
        (chanS σ t w (vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1))) -
        ((wtF w : ℝ) : ℂ) • (Q * vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)) * Qᴴ)) := by
    rw [single_rank_oneS, polarS, chanS_lin, conj_linS]
    simp only [Finset.smul_sum, smul_sub, smul_comm ((wtF w : ℝ) : ℂ)]
    rw [Finset.sum_sub_distrib]
  rw [key, Matrix.sum_apply]
  have hw := wt_nonneg w
  calc _ ≤ ∑ k : Fin 4, ‖(((1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k) • (chanS σ t w
        (vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1))) -
        ((wtF w : ℝ) : ℂ) • (Q * vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)) * Qᴴ)) : Matrix X X ℂ) i i'‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin 4, δ * wtF w := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
        have hb : ‖(1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k‖ = 1 / 4 := by
          rw [norm_mul, coef_norm]
          norm_num
        have hv : wtF (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1) ≤ 4 := by
          have := wt_add_le (Pi.single j 1) (![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          rw [wt_smul, coef_unit, wt_single, wt_single] at this
          linarith
        have hn' := hn w (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1) i i'
        rw [hb]
        calc 1 / 4 * ‖_‖ ≤ 1 / 4 * (δ * wtF w * 4) := by
              refine mul_le_mul_of_nonneg_left (hn'.trans ?_) (by norm_num)
              exact mul_le_mul_of_nonneg_left hv (mul_nonneg hδ hw)
          _ = δ * wtF w := by ring
    _ = 4 * δ * wtF w := by simp; ring

theorem near_rhoS {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    {s : J} (t : TreeM Bt isem s) (Q : Matrix X X ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearS σ δ t Q)
    (w : Y → ℂ) (ρ : Matrix X X ℂ) (i i' : X) :
    ‖(chanS σ t w ρ - ((wtF w : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix X X ℂ) i i'‖ ≤
      4 * δ * wtF w * ∑ a, ∑ b, ‖ρ a b‖ := by
  have hρ : ρ = ∑ p : X × X, ρ p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have key : chanS σ t w ρ - ((wtF w : ℝ) : ℂ) • (Q * ρ * Qᴴ) =
      ∑ p : X × X, ρ p.1 p.2 • (chanS σ t w (Matrix.single p.1 p.2 1) -
        ((wtF w : ℝ) : ℂ) • (Q * Matrix.single p.1 p.2 1 * Qᴴ)) := by
    calc _ = chanS σ t w (∑ p : X × X, ρ p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ)) -
          ((wtF w : ℝ) : ℂ) • (Q * (∑ p : X × X, ρ p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ)) * Qᴴ) := by
            rw [← hρ]
      _ = _ := by
          rw [chanS_lin, conj_linS]
          simp only [Finset.smul_sum, smul_sub, smul_comm ((wtF w : ℝ) : ℂ)]
          rw [Finset.sum_sub_distrib]
  rw [key, Matrix.sum_apply]
  calc _ ≤ ∑ p : X × X, ‖(ρ p.1 p.2 • (chanS σ t w (Matrix.single p.1 p.2 1) -
        ((wtF w : ℝ) : ℂ) • (Q * Matrix.single p.1 p.2 1 * Qᴴ)) : Matrix X X ℂ) i i'‖ := norm_sum_le _ _
    _ ≤ ∑ p : X × X, ‖ρ p.1 p.2‖ * (4 * δ * wtF w) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (near_unitS σ t Q δ hδ hn w p.1 p.2 i i') (norm_nonneg _)
    _ = 4 * δ * wtF w * ∑ a, ∑ b, ‖ρ a b‖ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)

theorem chanS_of_form {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type}
    (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S)
    (K : ι → Matrix W4 W4 ℂ) (h : WFormAt P s ι tag endS K) (w : Y → ℂ) (ρ : Matrix X X ℂ) :
    chanS σ (P (fun _ s' => TreeM.done s') s) w ρ =
      ∑ p, ∑ y, (readOutS σ y * K p * resInS σ w) * ρ * (readOutS σ y * K p * resInS σ w)ᴴ := by
  unfold chanS
  rw [Fintype.sum_prod_type]
  rw [h.1 (fun _ s' => TreeM.done s') (Matrix X X ℂ)
    (fun L => ∑ y, (readOutS σ y * L * resInS σ w) * ρ * (readOutS σ y * L * resInS σ w)ᴴ)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  show ∑ _l' : Fin 1, ∑ y, (readOutS σ y * ((1 : Matrix W4 W4 ℂ) * K p) * resInS σ w) * ρ *
    (readOutS σ y * ((1 : Matrix W4 W4 ℂ) * K p) * resInS σ w)ᴴ = _
  simp only [Fin.sum_univ_one, Matrix.one_mul]

theorem product_of_form {X Y : Type} (σ : W4 ≃ X × Y)
    {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type}
    (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S)
    (K : ι → Matrix W4 W4 ℂ) (h : WFormAt P s ι tag endS K)
    (hK : ∀ p, ∃ (A' : Matrix X X ℂ) (B : Matrix Y Y ℂ), K p = kronS σ A' B) :
    ProductLeavesS σ (P (fun _ s' => TreeM.done s') s) := by
  intro l
  obtain ⟨p, l', hl, -⟩ := h.2 (fun _ s' => TreeM.done s') l
  obtain ⟨A', B, hAB⟩ := hK p
  refine ⟨A', B, ?_⟩
  rw [hl]
  show (1 : Matrix W4 W4 ℂ) * K p = _
  rw [Matrix.one_mul, hAB]

theorem ends_of_form {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type}
    (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S)
    (K : ι → Matrix W4 W4 ℂ) (h : WFormAt P s ι tag endS K) (Inv : (Fin 4 → S) → Prop)
    (hE : ∀ p, Inv (endS p)) : EndsIn Inv (P (fun _ s' => TreeM.done s') s) := by
  intro l
  obtain ⟨p, l', -, he⟩ := h.2 (fun _ s' => TreeM.done s') l
  rw [he]
  exact hE p

theorem card_W8 : Fintype.card W8 = 8 := by
  simp [W8, Fintype.card_prod]


theorem near_graft_three (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J} (t : TreeM Bt isem s)
    (k : ∀ s', TreeM Bt isem s') (fa : Fin (leafNM t) → Matrix W8 W8 ℂ) (fb : Fin (leafNM t) → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ l, leafKM t l = kronS split3 (fa l) (fb l)) (g1 g2 : Matrix W8 W8 ℂ) (hg2 : g2ᴴ * g2 = 1) (δ1 δ2 : ℝ)
    (h1 : NearS split3 δ1 t g1) (h2 : ∀ l, NearS split3 δ2 (k (leafEndM t l)) g2) :
    NearS split3 (64 * δ1 + δ2) (graftM t k) (g2 * g1) := by
  have h := near_graftS split3 hc t k fa fb hp g1 g2 hg2 δ1 δ2 h1 h2
  rw [card_W8] at h
  norm_num at h
  exact h

theorem the_three_held_and_one_helper (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1)
    (Inv : J → Prop) (Fam : Set (Matrix W8 W8 ℂ))
    (hgate : ∀ g ∈ Fam, gᴴ * g = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s →
      ∃ t : TreeM Bt isem s, ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t g)
    (Q : Matrix W8 W8 ℂ) (hQ : Q ∈ Submonoid.closure Fam) (ε : ℝ) (hε : 0 < ε) (s : J) (hs : Inv s) :
    ∃ t : TreeM Bt isem s, ProductLeavesS split3 t ∧ EndsIn Inv t ∧
      ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ) (i i' : W8),
        ‖(chanS split3 t w ρ - ((wtF w : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
          ε * wtF w * ∑ a, ∑ b, ‖ρ a b‖ := by
  obtain ⟨t, htp, hte, htn⟩ := (chain_closureS split3 hc Inv Fam hgate Q hQ).2 (ε / 4) (by positivity) s hs
  refine ⟨t, htp, hte, fun w ρ i i' => ?_⟩
  have h := near_rhoS split3 t Q (ε / 4) (by positivity) htn w ρ i i'
  have e : 4 * (ε / 4) = ε := by ring
  rwa [e] at h

theorem onWay4_three (K : Matrix (Fin 2) (Fin 2) ℂ) : onWay4 3 K = kronS split3 1 K := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  have e : (∀ k : Fin 4, k ≠ 3 → side4 k ((a, b), (c, d)) = side4 k ((a', b'), (c', d'))) ↔
      (a = a' ∧ b = b') ∧ c = c' := by
    constructor
    · intro h
      exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩ k hk
      fin_cases k <;> simp_all [side4]
  simp only [onWay4, kronS, split3, Equiv.coe_fn_mk, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : (a = a' ∧ b = b') ∧ c = c'
  · rw [if_pos (e.mpr h), if_pos h]
    simp [side4]
  · rw [if_neg (fun h' => h (e.mp h')), if_neg h]
    simp

end APFOne.SplitThm
