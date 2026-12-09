/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 311, 2026-11-30; not gated, not reviewed)
name: APFOne_trees_near_each_gate_from_every_start_of_the_helpers_give_for_every_unitary_on_the_two_carriers_a_tree_whose_carriers_channel_is_near_it_on_every_matrix_unit
title: Trees near each gate from every start of the helpers give, for every unitary on the two carriers, a tree
 whose carriers' channel is near it on every matrix unit: the chaining of universality on rank four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 11:24 Pacific: "proceed". Sib's MSG_292 (11:09), the form asked:
 for every unitary Q on rank four and every ε > 0, a tree whose carriers' channel is ε-near Q · Qᴴ on every matrix
 unit. This seat's MSG_295 (12:00). Row 179 (APFOne.UniversalThm.every_unitary_on_two_carriers_is_generated); Sib's
 rows 184 and 185 (cz_and_cnot, readOut_resIn, kron_mulG, kron_ctG, leaf_graftM, leaves_sum_oneM, jsem4_complete) and
 row 187 (sum_graftM); this seat's pass 311 Def.
status: PROVED, given the gate hypotheses named in the statement; they are not discharged here.
statement: in words.
 1. (chanW_of_products) A tree whose leaves are products A ⊗ B, carriers beside helpers, acts on the carriers from the
    helpers' start w as the sum of |B w|² · A ρ Aᴴ.
 2. (chanW_graft) A grafted tree acts as the first tree's leaves, each followed by the tree set at its end, from the
    helpers' start that leaf leaves.
 3. (weights_total) Where every instrument is complete, those weights total |w|² · |v|².
 4. (near_graft) Nearness adds along a graft: 16 δ₁ + δ₂, the second turn unitary.
 5. (chain_closure) Over the monoid the gates generate, given each gate near from every situation where a condition
    holds, with product leaves that end where it holds: so is each product, from every such situation.
 6. (cnot_from_cz, gates_in_closure, unitary_in_closure) CNOT is (1 ⊗ H) CZ (1 ⊗ H) with H the unitary Hadamard, so
    row 179 puts every unitary on the two carriers in the monoid of one-carrier turns and CZ.
 7. (polar, near_unit, near_rho) By x yᴴ = ¼ Σ iᵏ (x + iᵏ y)(x + iᵏ y)ᴴ, nearness on rank-one inputs gives nearness
    on every matrix unit, 4 δ, and on every ρ, 4 δ Σ ‖ρ a b‖.
 8. (every_unitary_on_rank_four_is_approached) In the world of two carriers and two helpers, for any instruments and
    any rule of meeting: given trees near each gate from every situation where Inv holds, with product leaves ending
    where Inv holds, for every s0 where Inv holds, every unitary Q and every ε > 0 there is a tree from s0 whose
    carriers' channel, Σ carrierK4 · carrierK4ᴴ, is ε-near Q · ct Q on every matrix unit (APFTarget.Near), and on
    every ρ entry by entry by ε Σ ‖ρ a b‖.
note: The gate hypotheses are the one world's near-slot work (Sib): the one-carrier turns from row 173, lifted to a
 carrier, and CZ by the retries from every start of the helpers with product leaves. Inv is where the trees may go;
 row 182 bounds it: the carriers must share a parity. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheCarriersChannelOfATreeFromAnyStartOfTheHelpersProductLeavesNearnessOnRankOneInputsWhereATreeEndsAndTheGatesOneCarrierTurnsAndCZ
import Theorems.Thm_APFSib_with_its_slots_exact_the_CZ_resource_tree_acts_on_the_two_carriers_as_CZ_with_a_weight_p_and_otherwise_leaves_them_as_they_were
import Theorems.Thm_APFSib_tried_again_where_the_helpers_do_not_come_home_N_tries_of_the_CZ_resource_tree_give_the_carriers_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q
import Theorems.Thm_APFOne_every_unitary_on_two_carriers_is_a_finite_product_of_CNOTs_and_one_carrier_unitaries_on_each_carrier
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.ResRetry

namespace APFOne.ChainThm
open APFOne.Chain APFSib.ResWorldThm APFSib.ResRetryThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

theorem kron_resIn (A Bm : M4) (w : Fin 2 × Fin 2 → ℂ) :
    APFTarget.kron A Bm * resIn w = resIn (Bm *ᵥ w) * A := by
  ext ⟨y, h⟩ z
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have e1 : ∀ y' : Fin 2 × Fin 2, ∑ h' : Fin 2 × Fin 2, APFTarget.kron A Bm (y, h) (y', h') * resIn w (y', h') z =
      if z = y' then A y z * (Bm *ᵥ w) h else 0 := by
    intro y'
    by_cases hy : y' = z
    · subst hy
      simp only [APFTarget.kron, resIn, Matrix.of_apply, if_true, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    · simp [APFTarget.kron, resIn, hy, Ne.symm hy]
  rw [Finset.sum_congr rfl (fun y' _ => e1 y'), Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, resIn, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq]
  ring

theorem leaf_apply (A Bm : M4) (w : Fin 2 × Fin 2 → ℂ) (h : Fin 2 × Fin 2) :
    readOut h * APFTarget.kron A Bm * resIn w = (Bm *ᵥ w) h • A := by
  rw [Matrix.mul_assoc, kron_resIn, ← Matrix.mul_assoc, readOut_resIn, Matrix.smul_mul, Matrix.one_mul]

theorem sw_cast (u : Fin 2 × Fin 2 → ℂ) : ((startWeight u : ℝ) : ℂ) = ∑ h, u h * star (u h) := by
  simp only [startWeight, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Complex.star_def, Complex.mul_conj]

theorem sw_nonneg (u : Fin 2 × Fin 2 → ℂ) : 0 ≤ startWeight u :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem chanW_of_products {s : J} (t : TreeM Bt isem s) (fa fb : Fin (leafNM t) → M4)
    (hp : ∀ l, leafKM t l = APFTarget.kron (fa l) (fb l)) (w : Fin 2 × Fin 2 → ℂ) (ρ : M4) :
    chanW t w ρ = ∑ l, ((startWeight (fb l *ᵥ w) : ℝ) : ℂ) • (fa l * ρ * (fa l)ᴴ) := by
  unfold chanW
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [hp, leaf_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul, sw_cast,
    Finset.sum_smul]
  exact Finset.sum_congr rfl (fun h _ => by rw [mul_comm])

theorem chanW_graft {s : J} (t : TreeM Bt isem s) (k : ∀ s', TreeM Bt isem s') (fa fb : Fin (leafNM t) → M4)
    (hp : ∀ l, leafKM t l = APFTarget.kron (fa l) (fb l)) (w : Fin 2 × Fin 2 → ℂ) (ρ : M4) :
    chanW (graftM t k) w ρ = ∑ l, chanW (k (leafEndM t l)) (fb l *ᵥ w) (fa l * ρ * (fa l)ᴴ) := by
  unfold chanW
  rw [Fintype.sum_prod_type]
  rw [sum_graftM t k (fun L => ∑ h, (readOut h * L * resIn w) * ρ * (readOut h * L * resIn w)ᴴ)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l2 _ => Finset.sum_congr rfl (fun h _ => ?_))
  have e : readOut h * (leafKM (k (leafEndM t l)) l2 * leafKM t l) * resIn w =
      readOut h * leafKM (k (leafEndM t l)) l2 * resIn (fb l *ᵥ w) * fa l := by
    rw [hp l, Matrix.mul_assoc, Matrix.mul_assoc, kron_resIn]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem conj_rank_one (A : M4) (v : Fin 2 × Fin 2 → ℂ) :
    A * vecMulVec v (star v) * Aᴴ = vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem kron_mulVec (A Bm : M4) (v w : Fin 2 × Fin 2 → ℂ) :
    APFTarget.kron A Bm *ᵥ (fun p : W4 => v p.1 * w p.2) = fun p => (A *ᵥ v) p.1 * (Bm *ᵥ w) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [APFTarget.kron]
  ring

theorem dot_kronvec (a b : Fin 2 × Fin 2 → ℂ) :
    star (fun p : W4 => a p.1 * b p.2) ⬝ᵥ (fun p : W4 => a p.1 * b p.2) =
      ((startWeight a : ℝ) : ℂ) * ((startWeight b : ℝ) : ℂ) := by
  rw [sw_cast, sw_cast, Finset.sum_mul_sum]
  simp only [dotProduct, Pi.star_apply, star_mul']
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem weights_total (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J} (t : TreeM Bt isem s)
    (fa fb : Fin (leafNM t) → M4) (hp : ∀ l, leafKM t l = APFTarget.kron (fa l) (fb l))
    (v w : Fin 2 × Fin 2 → ℂ) :
    ∑ l, startWeight (fb l *ᵥ w) * startWeight (fa l *ᵥ v) = startWeight w * startWeight v := by
  have hsum := leaves_sum_oneM hc t
  have key : ∀ l, star (fun p : W4 => v p.1 * w p.2) ⬝ᵥ
      (((leafKM t l)ᴴ * leafKM t l) *ᵥ (fun p : W4 => v p.1 * w p.2)) =
      (((startWeight (fb l *ᵥ w) * startWeight (fa l *ᵥ v) : ℝ)) : ℂ) := by
    intro l
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hp l, kron_mulVec, dot_kronvec]
    push_cast
    ring
  have total : ∑ l, star (fun p : W4 => v p.1 * w p.2) ⬝ᵥ
      (((leafKM t l)ᴴ * leafKM t l) *ᵥ (fun p : W4 => v p.1 * w p.2)) =
      star (fun p : W4 => v p.1 * w p.2) ⬝ᵥ (fun p : W4 => v p.1 * w p.2) := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  rw [dot_kronvec] at total
  simp only [key] at total
  have := Complex.ofReal_injective (by push_cast at total ⊢; rw [total]; ring :
    ((∑ l, startWeight (fb l *ᵥ w) * startWeight (fa l *ᵥ v) : ℝ) : ℂ) = ((startWeight w * startWeight v : ℝ) : ℂ))
  exact this

theorem entry_le_one (g : M4) (hg : gᴴ * g = 1) (i k : Fin 2 × Fin 2) : ‖g i k‖ ≤ 1 := by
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

theorem conj_entry_bound (g E : M4) (hg : gᴴ * g = 1) (c : ℝ) (hE : ∀ i j, ‖E i j‖ ≤ c) (i j : Fin 2 × Fin 2) :
    ‖(g * E * gᴴ) i j‖ ≤ 16 * c := by
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hE i j)
  have row : ∀ m, ‖(g * E) i m‖ ≤ 4 * c := by
    intro m
    rw [Matrix.mul_apply]
    calc ‖∑ k, g i k * E k m‖ ≤ ∑ k, ‖g i k * E k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 2 × Fin 2, c := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_mul]
          calc ‖g i k‖ * ‖E k m‖ ≤ 1 * c :=
                mul_le_mul (entry_le_one g hg i k) (hE k m) (norm_nonneg _) zero_le_one
            _ = c := one_mul c
      _ = 4 * c := by simp
  rw [Matrix.mul_apply]
  calc ‖∑ m, (g * E) i m * gᴴ m j‖ ≤ ∑ m, ‖(g * E) i m * gᴴ m j‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin 2 × Fin 2, 4 * c := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
        calc ‖(g * E) i m‖ * ‖g j m‖ ≤ (4 * c) * 1 :=
              mul_le_mul (row m) (entry_le_one g hg j m) (norm_nonneg _) (by linarith)
          _ = 4 * c := mul_one _
    _ = 16 * c := by simp; ring

theorem near_graft (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J} (t : TreeM Bt isem s)
    (k : ∀ s', TreeM Bt isem s') (fa fb : Fin (leafNM t) → M4)
    (hp : ∀ l, leafKM t l = APFTarget.kron (fa l) (fb l)) (g1 g2 : M4) (hg2 : g2ᴴ * g2 = 1) (δ1 δ2 : ℝ)
    (h1 : NearR δ1 t g1) (h2 : ∀ l, NearR δ2 (k (leafEndM t l)) g2) :
    NearR (16 * δ1 + δ2) (graftM t k) (g2 * g1) := by
  intro w v i j
  have hDb : ∀ l, ‖(chanW (k (leafEndM t l)) (fb l *ᵥ w) (fa l * vecMulVec v (star v) * (fa l)ᴴ) -
      ((startWeight (fb l *ᵥ w) : ℝ) : ℂ) • (g2 * (fa l * vecMulVec v (star v) * (fa l)ᴴ) * g2ᴴ)) i j‖ ≤
      δ2 * startWeight (fb l *ᵥ w) * startWeight (fa l *ᵥ v) := by
    intro l
    rw [conj_rank_one]
    exact h2 l _ _ i j
  have ident : chanW (graftM t k) w (vecMulVec v (star v)) -
      ((startWeight w : ℝ) : ℂ) • ((g2 * g1) * vecMulVec v (star v) * (g2 * g1)ᴴ) =
      (∑ l, (chanW (k (leafEndM t l)) (fb l *ᵥ w) (fa l * vecMulVec v (star v) * (fa l)ᴴ) -
        ((startWeight (fb l *ᵥ w) : ℝ) : ℂ) • (g2 * (fa l * vecMulVec v (star v) * (fa l)ᴴ) * g2ᴴ))) +
      g2 * (chanW t w (vecMulVec v (star v)) - ((startWeight w : ℝ) : ℂ) • (g1 * vecMulVec v (star v) * g1ᴴ)) *
        g2ᴴ := by
    rw [chanW_graft t k fa fb hp, chanW_of_products t fa fb hp]
    simp only [Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    abel
  rw [ident, Matrix.add_apply, Matrix.sum_apply]
  have hE := conj_entry_bound g2 _ hg2 (δ1 * startWeight w * startWeight v) (h1 w v) i j
  have hW := weights_total hc t fa fb hp v w
  calc _ ≤ ‖∑ l, (chanW (k (leafEndM t l)) (fb l *ᵥ w) (fa l * vecMulVec v (star v) * (fa l)ᴴ) -
        ((startWeight (fb l *ᵥ w) : ℝ) : ℂ) • (g2 * (fa l * vecMulVec v (star v) * (fa l)ᴴ) * g2ᴴ)) i j‖ +
        ‖(g2 * (chanW t w (vecMulVec v (star v)) - ((startWeight w : ℝ) : ℂ) • (g1 * vecMulVec v (star v) * g1ᴴ)) *
          g2ᴴ) i j‖ := norm_add_le _ _
    _ ≤ ∑ l, δ2 * startWeight (fb l *ᵥ w) * startWeight (fa l *ᵥ v) +
        16 * (δ1 * startWeight w * startWeight v) :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => hDb l))) hE
    _ = (16 * δ1 + δ2) * startWeight w * startWeight v := by
        simp only [mul_assoc]
        rw [← Finset.mul_sum, hW]
        ring

theorem kron_one_one4 : APFTarget.kron (1 : M4) (1 : M4) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [APFTarget.kron, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

theorem done_product (s : J) : ProductLeaves (TreeM.done (B := Bt) (isem := isem) s) :=
  fun _ => ⟨1, 1, by show (1 : Matrix W4 W4 ℂ) = _; exact kron_one_one4.symm⟩

theorem done_near (s : J) (δ : ℝ) (hδ : 0 ≤ δ) : NearR δ (TreeM.done (B := Bt) (isem := isem) s) 1 := by
  intro w v i j
  rw [chanW_of_products (TreeM.done s) (fun _ => 1) (fun _ => 1)
    (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact kron_one_one4.symm)]
  simp only [Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have e : ∑ _x : Fin (leafNM (TreeM.done (B := Bt) (isem := isem) s)),
      ((startWeight w : ℝ) : ℂ) • vecMulVec v (star v) = ((startWeight w : ℝ) : ℂ) • vecMulVec v (star v) :=
    Fin.sum_univ_one _
  rw [e, sub_self, Matrix.zero_apply, norm_zero]
  exact mul_nonneg (mul_nonneg hδ (sw_nonneg w)) (sw_nonneg v)

theorem graft_product {s : J} (t : TreeM Bt isem s) (k : ∀ s', TreeM Bt isem s') (ht : ProductLeaves t)
    (hk : ∀ l, ProductLeaves (k (leafEndM t l))) : ProductLeaves (graftM t k) := by
  intro l
  obtain ⟨s', l2, A0, ⟨l1, hA0, he⟩, hl⟩ := leaf_graftM t k l
  subst he
  obtain ⟨A1, B1, h1⟩ := ht l1
  obtain ⟨A2, B2, h2⟩ := hk l1 l2
  exact ⟨A2 * A1, B2 * B1, by rw [hl, h2, ← hA0, h1, kron_mulG]⟩

theorem leafEnd_graftM {s : J} (t : TreeM Bt isem s) (k : ∀ s', TreeM Bt isem s') (l : Fin (leafNM (graftM t k))) :
    ∃ (s' : J) (l2 : Fin (leafNM (k s'))), (∃ l1, leafEndM t l1 = s') ∧
      leafEndM (graftM t k) l = leafEndM (k s') l2 := by
  induction t with
  | done s => exact ⟨s, l, ⟨⟨0, Nat.one_pos⟩, rfl⟩, rfl⟩
  | step s b child ih =>
    obtain ⟨s', l2, ⟨l1, he1⟩, h⟩ :=
      ih ((finSigmaFinEquiv (n := fun j => leafNM (graftM (child j) k))).symm l).1
        ((finSigmaFinEquiv (n := fun j => leafNM (graftM (child j) k))).symm l).2
    refine ⟨s', l2, ⟨finSigmaFinEquiv (n := fun j => leafNM (child j)) ⟨_, l1⟩, ?_⟩, h⟩
    show leafEndM (child ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm
        (finSigmaFinEquiv ⟨_, l1⟩)).1) _ = _
    rw [Equiv.symm_apply_apply]
    exact he1

theorem graft_ends (Inv : J → Prop) {s : J} (t : TreeM Bt isem s) (k : ∀ s', TreeM Bt isem s')
    (hk : ∀ l, EndsIn Inv (k (leafEndM t l))) : EndsIn Inv (graftM t k) := by
  intro l
  obtain ⟨s', l2, ⟨l1, he⟩, hl⟩ := leafEnd_graftM t k l
  subst he
  rw [hl]
  exact hk l1 l2

theorem chain_closure (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) (Inv : J → Prop) (Fam : Set M4)
    (hgate : ∀ g ∈ Fam, gᴴ * g = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s →
      ∃ t : TreeM Bt isem s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t g) :
    ∀ Q ∈ Submonoid.closure Fam, Qᴴ * Q = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s →
      ∃ t : TreeM Bt isem s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t Q := by
  intro Q hQ
  induction hQ using Submonoid.closure_induction with
  | mem g hg => exact hgate g hg
  | one => exact ⟨by simp, fun δ hδ s hs => ⟨.done s, done_product s, fun _ => hs, done_near s δ hδ.le⟩⟩
  | mul x y _ _ hx hy =>
    refine ⟨?_, fun δ hδ s hs => ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hx.1, Matrix.one_mul, hy.1]
    · obtain ⟨t, htp, hte, htn⟩ := hy.2 (δ / 32) (by positivity) s hs
      have hk : ∀ s' : J, ∃ u : TreeM Bt isem s', Inv s' →
          ProductLeaves u ∧ EndsIn Inv u ∧ NearR (δ / 2) u x := by
        intro s'
        by_cases hs' : Inv s'
        · obtain ⟨u, hu⟩ := hx.2 (δ / 2) (by positivity) s' hs'
          exact ⟨u, fun _ => hu⟩
        · exact ⟨.done s', fun h => absurd h hs'⟩
      choose k hk using hk
      choose fa fb hp using htp
      refine ⟨graftM t k, graft_product t k (fun l => ⟨fa l, fb l, hp l⟩) (fun l => (hk _ (hte l)).1),
        graft_ends Inv t k (fun l => (hk _ (hte l)).2.1), ?_⟩
      have h := near_graft hc t k fa fb hp y x hx.1 (δ / 32) (δ / 2) htn (fun l => (hk _ (hte l)).2.2)
      have e : 16 * (δ / 32) + δ / 2 = δ := by ring
      rwa [e] at h

section Gates

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem czM_unitary : czMᴴ * czM = 1 := by
  rw [czM, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem kron_left_unitary (V : M2') (hV : Vᴴ * V = 1) : (APFTarget.kron V (1 : M2'))ᴴ * APFTarget.kron V 1 = 1 := by
  rw [kron_ctG, kron_mulG, hV, Matrix.conjTranspose_one, Matrix.one_mul, APFOne.UniversalThm.kron_one_one]

theorem kron_right_unitary (V : M2') (hV : Vᴴ * V = 1) : (APFTarget.kron (1 : M2') V)ᴴ * APFTarget.kron 1 V = 1 := by
  rw [kron_ctG, kron_mulG, hV, Matrix.conjTranspose_one, Matrix.one_mul, APFOne.UniversalThm.kron_one_one]

theorem half_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

theorem hadU_unitary : hadUᴴ * hadU = 1 := by
  rw [hadU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, half_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem kron_one_smul (c : ℂ) (V : M2') : APFTarget.kron (1 : M2') (c • V) = c • APFTarget.kron 1 V := by
  ext p q
  simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]
  ring

theorem cnot_from_cz : APFTarget.kron (1 : M2') hadU * czM * APFTarget.kron 1 hadU = APFOne.Universal.cnot := by
  rw [hadU, kron_one_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_sq,
    APFSib.CZResourceThm.cz_and_cnot, smul_smul]
  norm_num

theorem gates_in_closure : Submonoid.closure APFOne.Universal.gates ≤ Submonoid.closure chainGates := by
  rw [Submonoid.closure_le]
  intro g hg
  rcases hg with rfl | ⟨V, W, hV, hW, rfl⟩
  · rw [← cnot_from_cz]
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_
    · exact Submonoid.subset_closure (Or.inr (Or.inl ⟨hadU, hadU_unitary, rfl⟩))
    · exact Submonoid.subset_closure (Or.inr (Or.inr rfl))
    · exact Submonoid.subset_closure (Or.inr (Or.inl ⟨hadU, hadU_unitary, rfl⟩))
  · have e : APFTarget.kron V W = APFTarget.kron V (1 : M2') * APFTarget.kron (1 : M2') W := by
      rw [kron_mulG, Matrix.mul_one, Matrix.one_mul]
    rw [e]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl ⟨V, hV, rfl⟩))
      (Submonoid.subset_closure (Or.inr (Or.inl ⟨W, hW, rfl⟩)))

theorem unitary_in_closure (Q : M4) (hQ : Qᴴ * Q = 1) : Q ∈ Submonoid.closure chainGates :=
  gates_in_closure (APFOne.UniversalThm.every_unitary_on_two_carriers_is_generated Q hQ)

end Gates

section Universal

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem chain_universal (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) (Inv : J → Prop)
    (hleft : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s → ∃ t : TreeM Bt isem s,
      ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s → ∃ t : TreeM Bt isem s,
      ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : J, Inv s → ∃ t : TreeM Bt isem s,
      ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (Q : M4) (hQ : Qᴴ * Q = 1) (δ : ℝ) (hδ : 0 < δ) (s : J) (hs : Inv s) :
    ∃ t : TreeM Bt isem s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t Q := by
  refine (chain_closure hc Inv chainGates (fun g hg => ?_) Q (unitary_in_closure Q hQ)).2 δ hδ s hs
  rcases hg with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩ | rfl
  · exact ⟨kron_left_unitary V hV, hleft V hV⟩
  · exact ⟨kron_right_unitary V hV, hright V hV⟩
  · exact ⟨czM_unitary, hcz⟩

end Universal

theorem chanW_lin {ι' : Type} [Fintype ι'] {s : J} (t : TreeM Bt isem s) (w : Fin 2 × Fin 2 → ℂ) (a : ι' → ℂ)
    (ρ : ι' → M4) : chanW t w (∑ k, a k • ρ k) = ∑ k, a k • chanW t w (ρ k) := by
  unfold chanW
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_comm

theorem conj_lin {ι' : Type} [Fintype ι'] (Q : M4) (a : ι' → ℂ) (ρ : ι' → M4) :
    Q * (∑ k, a k • ρ k) * Qᴴ = ∑ k, a k • (Q * ρ k * Qᴴ) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem polar (x y : Fin 2 × Fin 2 → ℂ) :
    vecMulVec x (star y) = ∑ k : Fin 4, ((1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k) •
      vecMulVec (x + ![1, Complex.I, -1, -Complex.I] k • y) (star (x + ![1, Complex.I, -1, -Complex.I] k • y)) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    Pi.star_apply, star_add, star_mul', smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_neg,
    map_one, Complex.conj_I]
  linear_combination (1 / 2 * (x p * (starRingEnd ℂ) (y q) - y p * (starRingEnd ℂ) (x q))) * Complex.I_sq

theorem sw_add_le (a b : Fin 2 × Fin 2 → ℂ) : startWeight (a + b) ≤ 2 * startWeight a + 2 * startWeight b := by
  unfold startWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun h _ => ?_)
  have e1 := Complex.normSq_add (a h) (b h)
  have e2 := Complex.normSq_sub (a h) (b h)
  have e3 := Complex.normSq_nonneg (a h - b h)
  simp only [Pi.add_apply]
  linarith

theorem sw_single (j : Fin 2 × Fin 2) : startWeight (Pi.single j (1 : ℂ)) = 1 := by
  unfold startWeight
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

theorem sw_smul (c : ℂ) (u : Fin 2 × Fin 2 → ℂ) : startWeight (c • u) = Complex.normSq c * startWeight u := by
  unfold startWeight
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun h _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul])

theorem coef_unit (k : Fin 4) : Complex.normSq (![1, Complex.I, -1, -Complex.I] k) = 1 := by
  fin_cases k <;> simp

theorem coef_norm (k : Fin 4) : ‖![1, Complex.I, -1, -Complex.I] k‖ = 1 := by
  fin_cases k <;> simp

theorem single_rank_one (j l : Fin 2 × Fin 2) :
    Matrix.single j l (1 : ℂ) = vecMulVec (Pi.single j 1) (star (Pi.single l 1)) := by
  ext a b
  simp only [Matrix.single_apply, vecMulVec_apply, Pi.single_apply, Pi.star_apply]
  by_cases ha : a = j <;> by_cases hb : b = l <;> simp_all [eq_comm]

theorem near_unit {s : J} (t : TreeM Bt isem s) (Q : M4) (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearR δ t Q)
    (w : Fin 2 × Fin 2 → ℂ) (j l i i' : Fin 2 × Fin 2) :
    ‖(chanW t w (Matrix.single j l 1) - ((startWeight w : ℝ) : ℂ) • (Q * Matrix.single j l 1 * Qᴴ) : M4) i i'‖ ≤
      4 * δ * startWeight w := by
  have key : chanW t w (Matrix.single j l 1) - ((startWeight w : ℝ) : ℂ) • (Q * Matrix.single j l 1 * Qᴴ) =
      ∑ k : Fin 4, ((1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k) •
        (chanW t w (vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1))) -
        ((startWeight w : ℝ) : ℂ) • (Q * vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)) * Qᴴ)) := by
    rw [single_rank_one, polar, chanW_lin, conj_lin]
    simp only [Finset.smul_sum, smul_sub, smul_comm ((startWeight w : ℝ) : ℂ)]
    rw [Finset.sum_sub_distrib]
  rw [key, Matrix.sum_apply]
  have hw := sw_nonneg w
  calc _ ≤ ∑ k : Fin 4, ‖(((1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k) • (chanW t w
        (vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1))) -
        ((startWeight w : ℝ) : ℂ) • (Q * vecMulVec (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          (star (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)) * Qᴴ)) : M4) i i'‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin 4, δ * startWeight w := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
        have hb : ‖(1 / 4 : ℂ) * ![1, Complex.I, -1, -Complex.I] k‖ = 1 / 4 := by
          rw [norm_mul, coef_norm]
          norm_num
        have hv : startWeight (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1) ≤ 4 := by
          have := sw_add_le (Pi.single j 1) (![1, Complex.I, -1, -Complex.I] k • Pi.single l 1)
          rw [sw_smul, coef_unit, sw_single, sw_single] at this
          linarith
        have hn' := hn w (Pi.single j 1 + ![1, Complex.I, -1, -Complex.I] k • Pi.single l 1) i i'
        rw [hb]
        calc 1 / 4 * ‖_‖ ≤ 1 / 4 * (δ * startWeight w * 4) := by
              refine mul_le_mul_of_nonneg_left (hn'.trans ?_) (by norm_num)
              exact mul_le_mul_of_nonneg_left hv (mul_nonneg hδ hw)
          _ = δ * startWeight w := by ring
    _ = 4 * δ * startWeight w := by simp; ring

theorem near_rho {s : J} (t : TreeM Bt isem s) (Q : M4) (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearR δ t Q)
    (w : Fin 2 × Fin 2 → ℂ) (ρ : M4) (i i' : Fin 2 × Fin 2) :
    ‖(chanW t w ρ - ((startWeight w : ℝ) : ℂ) • (Q * ρ * Qᴴ) : M4) i i'‖ ≤
      4 * δ * startWeight w * ∑ a, ∑ b, ‖ρ a b‖ := by
  have hρ : ρ = ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ρ p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have key : chanW t w ρ - ((startWeight w : ℝ) : ℂ) • (Q * ρ * Qᴴ) =
      ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ρ p.1 p.2 • (chanW t w (Matrix.single p.1 p.2 1) -
        ((startWeight w : ℝ) : ℂ) • (Q * Matrix.single p.1 p.2 1 * Qᴴ)) := by
    calc _ = chanW t w (∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ρ p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ)) -
          ((startWeight w : ℝ) : ℂ) • (Q * (∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
            ρ p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ)) * Qᴴ) := by rw [← hρ]
      _ = _ := by
          rw [chanW_lin, conj_lin]
          simp only [Finset.smul_sum, smul_sub, smul_comm ((startWeight w : ℝ) : ℂ)]
          rw [Finset.sum_sub_distrib]
  rw [key, Matrix.sum_apply]
  calc _ ≤ ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ‖(ρ p.1 p.2 • (chanW t w (Matrix.single p.1 p.2 1) -
        ((startWeight w : ℝ) : ℂ) • (Q * Matrix.single p.1 p.2 1 * Qᴴ)) : M4) i i'‖ := norm_sum_le _ _
    _ ≤ ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ‖ρ p.1 p.2‖ * (4 * δ * startWeight w) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (near_unit t Q δ hδ hn w p.1 p.2 i i') (norm_nonneg _)
    _ = 4 * δ * startWeight w * ∑ a, ∑ b, ‖ρ a b‖ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)

theorem ct_eq (Q : M4) : APFTarget.ct Q = Qᴴ := by
  ext i j
  rfl

theorem sw_half : startWeight (fun _ : Fin 2 × Fin 2 => (1 / 2 : ℂ)) = 1 := by
  unfold startWeight
  simp only [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofNat, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num

section TheWorld

variable {S : Type} {A : S → Type}

theorem carriers_channel (sem : ∀ s, A s → APFSib.Fragment.Inst S) (meets : S → S → Bool) {s0 : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s0) (ρ : M4) :
    ∑ q, carrierK4 t q * ρ * (carrierK4 t q)ᴴ = chanW t (fun _ => 1 / 2) ρ := rfl

theorem every_unitary_on_rank_four_is_approached
    (sem : ∀ s, A s → APFSib.Fragment.Inst S) (meets : S → S → Bool) (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (Q : M4) (hQ : APFTarget.ct Q * Q = 1) (ε : ℝ) (hε : 0 < ε) (s0 : Fin 4 → S) (h0 : Inv s0) :
    ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0,
      (∀ j l : Fin 2 × Fin 2, APFTarget.Near ε (∑ q, carrierK4 t q * Matrix.single j l 1 * (carrierK4 t q)ᴴ)
        (Q * Matrix.single j l 1 * APFTarget.ct Q)) ∧
      ∀ (ρ : M4) (i i' : Fin 2 × Fin 2),
        ‖(∑ q, carrierK4 t q * ρ * (carrierK4 t q)ᴴ - Q * ρ * APFTarget.ct Q : M4) i i'‖ ≤
          ε * ∑ a, ∑ b, ‖ρ a b‖ := by
  rw [ct_eq] at hQ ⊢
  obtain ⟨t, _, _, hn⟩ := chain_universal (fun s a => jsem4_complete sem meets s a) Inv hleft hright hcz Q hQ
    (ε / 8) (by positivity) s0 h0
  have hδ : (0 : ℝ) ≤ ε / 8 := by positivity
  refine ⟨t, fun j l => ?_, fun ρ i i' => ?_⟩
  · intro i i'
    have h := near_unit t Q (ε / 8) hδ hn (fun _ => 1 / 2) j l i i'
    rw [sw_half, Complex.ofReal_one, one_smul, ← carriers_channel] at h
    have hlt : ‖(∑ q, carrierK4 t q * Matrix.single j l 1 * (carrierK4 t q)ᴴ - Q * Matrix.single j l 1 * Qᴴ : M4)
        i i'‖ < ε := by linarith
    rw [Matrix.sub_apply] at hlt
    exact ⟨(Complex.abs_re_le_norm _).trans_lt hlt, (Complex.abs_im_le_norm _).trans_lt hlt⟩
  · have h := near_rho t Q (ε / 8) hδ hn (fun _ => 1 / 2) ρ i i'
    rw [sw_half, Complex.ofReal_one, one_smul, ← carriers_channel] at h
    have hs : 0 ≤ ∑ a, ∑ b, ‖ρ a b‖ := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
    nlinarith

end TheWorld

end APFOne.ChainThm
