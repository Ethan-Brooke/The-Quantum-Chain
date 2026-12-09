/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_retries_are_the_chainings_CZ_gate_their_leaves_are_products_they_end_where_a_condition_on_the_carriers_holds_and_come_near_CZ_from_every_start_of_the_helpers
title: The retries are the chaining's CZ gate: their leaves are products, they end where a condition on the carriers
 holds, and they come near CZ from every start of the helpers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 12:22 Pacific: "proceed". The builder's pass 311 (MSG_295, 12:00; MSG_296, 12:20): the
 chaining's form, with chanW, ProductLeaves, NearR, EndsIn and its main theorem every_unitary_on_rank_four_is_approached
 conditional on the gate hypotheses hleft, hright and hcz. This seat's retries (NOTE of 10:47) and their
 retry_leaf_form and retry_oneWeight, from every start of the helpers.
status: THEOREMS, on any world and any rule of meeting, with the slots' matrices, the tries' weights and the
 condition's keeping as hypotheses.
statement:
 1. rank_one_of_cols, contract_kron, kron_vecMulVec, kron_smul_smul, smul_kron_left: a map taking every vector to a
    multiple of one vector is rank one; a matrix on the four numbers between two rank-one maps on the helpers is a
    product, the matrix read between the two helper vectors on the carriers beside the outer rank-one map.
 2. succ_leaf_product: every leaf of the rest of a try, after a rank-one reset of the helpers, is a product.
 3. retry_product_leaves: every leaf of N tries is a product (ProductLeaves), from every start.
 4. retry_ends, step_endsIn, succ_ends_of_corr: the tries end where a condition holds when prep and the rest of a
    try keep it; where it asks only the carriers' situations, the rest of a try keeps it when the corrections do,
    since the meetings leave every situation as it was and the reads move only the helpers.
 5. resIn_iso, entry_le_weight, cz_conj_entry, retry_nearR: from every start w of the helpers, on every v vᴴ, each
    entry of the carriers' channel of N tries differs from |w|² · CZ v vᴴ CZᴴ by at most 2 (1 - q)^N |w|² |v|²
    (NearR (2 (1 - q)^N)). nearR_mono.
 6. the_retries_are_the_chainings_CZ_gate (and the form for a condition on the carriers alone): with q above nought,
    for every δ above nought and every situation where the condition holds, some number of tries has product
    leaves, ends where the condition holds and is NearR δ to CZ. This is the builder's hcz.
 7. every_unitary_on_rank_four_with_the_retries_as_CZ: the builder's main theorem with hcz supplied by 6; what is
    left open is hleft and hright, the one-carrier turns, and the condition's keeping.
note: The hypotheses are the slots' matrices, q, and that prep and the corrections keep the condition. That the one
 world's prep and corrections keep a condition on the carriers is not typed here. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSib_tried_again_where_the_helpers_do_not_come_home_N_tries_of_the_CZ_resource_tree_give_the_carriers_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q
import Theorems.Thm_APFOne_trees_near_each_gate_from_every_start_of_the_helpers_give_for_every_unitary_on_the_two_carriers_a_tree_whose_carriers_channel_is_near_it_on_every_matrix_unit

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.ResRetryThm APFOne.Chain

namespace APFSib.CZGateThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Algebra

theorem rank_one_of_cols (Kh : M4) (R : Fin 2 × Fin 2 → ℂ) (h : ∀ v, ∃ c : ℂ, Kh *ᵥ v = c • R) :
    ∃ φ : Fin 2 × Fin 2 → ℂ, Kh = vecMulVec R φ := by
  choose c hc using h
  refine ⟨fun j => c (Pi.single j 1), ?_⟩
  ext i j
  have := congrFun (hc (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at this
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [vecMulVec_apply, this, mul_comm]

/-- A matrix on the four numbers between two rank-one maps on the helpers is a product: the matrix read between the
two helper vectors on the carriers, beside the outer rank-one map on the helpers. -/
theorem contract_kron (D : Matrix W4 W4 ℂ) (Y r F φ : Fin 2 × Fin 2 → ℂ) :
    APFTarget.kron (1 : M4) (vecMulVec Y r) * D * APFTarget.kron (1 : M4) (vecMulVec F φ) =
      APFTarget.kron (Matrix.of fun x x' => ∑ h, ∑ h', r h * D (x, h) (x', h') * F h') (vecMulVec Y φ) := by
  have e1 : ∀ p k : W4, APFTarget.kron (1 : M4) (vecMulVec Y r) p k = if p.1 = k.1 then Y p.2 * r k.2 else 0 := by
    intro p k; simp only [APFTarget.kron, Matrix.one_apply, vecMulVec_apply]; split_ifs <;> ring
  have e2 : ∀ m p' : W4, APFTarget.kron (1 : M4) (vecMulVec F φ) m p' =
      if m.1 = p'.1 then F m.2 * φ p'.2 else 0 := by
    intro m p'; simp only [APFTarget.kron, Matrix.one_apply, vecMulVec_apply]; split_ifs <;> ring
  ext p p'
  rw [Matrix.mul_apply]
  have hin : ∀ m : W4, (APFTarget.kron (1 : M4) (vecMulVec Y r) * D) p m =
      Y p.2 * ∑ h, r h * D (p.1, h) m := by
    intro m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · simp only [e1, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      ring
    · intro k1 _ hk
      refine Finset.sum_eq_zero (fun k2 _ => ?_)
      rw [e1, if_neg (Ne.symm hk), zero_mul]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  simp only [hin, e2]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p'.1]
  · simp only [if_true, APFTarget.kron, Matrix.of_apply, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun h' _ => ?_))
    ring
  · intro m1 _ hm
    refine Finset.sum_eq_zero (fun m2 _ => ?_)
    rw [if_neg hm, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ _) hx

end Algebra

theorem kron_vecMulVec (a b c d : Fin 2 → ℂ) :
    APFTarget.kron (vecMulVec a b) (vecMulVec c d) =
      vecMulVec (fun p : Fin 2 × Fin 2 => a p.1 * c p.2) (fun q : Fin 2 × Fin 2 => b q.1 * d q.2) := by
  ext p q
  simp only [APFTarget.kron, vecMulVec_apply]
  ring

theorem kron_smul_smul {a b c d : Type} (x y : ℂ) (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    APFTarget.kron (x • A) (y • B) = (x * y) • APFTarget.kron A B := by
  ext p q
  simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]
  ring

theorem smul_kron_left {a b c d : Type} (x : ℂ) (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    x • APFTarget.kron A B = APFTarget.kron (x • A) B := by
  ext p q
  simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]
  ring

section Leaves

variable {S : Type} {A : S → Type}

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- Every leaf of the rest of a try, after a rank-one reset of the helpers, is a product: a map on the carriers
beside a rank-one map on the helpers. -/
theorem succ_leaf_product (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (s1 : Fin 4 → S) (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true)
    (l : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc))) (R φ : Fin 2 × Fin 2 → ℂ) :
    ∃ A' B' : M4, leafKM (succTree sem meets rd rdSide axis corr s1 hc) l * APFTarget.kron (1 : M4) (vecMulVec R φ) =
      APFTarget.kron A' B' := by
  obtain ⟨k1, l4, e3⟩ := leaf_stepM _ _ _ l
  obtain ⟨k2, l5, e4⟩ := leaf_stepM _ _ _ l4
  obtain ⟨j1, l6, e5⟩ := leaf_stepM _ _ _ l5
  obtain ⟨j2, l7, e6⟩ := leaf_stepM _ _ _ l6
  change Fin 2 at k1 k2
  obtain ⟨cc, hcc⟩ := hcorr _ _ _ _ _ _ _ l7
  obtain ⟨κ1, y1, hK1⟩ := hrd (s1 2) j1
  obtain ⟨κ2, y2, hK2⟩ := hrd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2
  set E1 : M2' := Matrix.diagonal fun x => star (corrC (decide (k1 = 0)) (decide (k2 = 0))
      (rdSide (s1 2) j1) (axis (s1 2)) (fun _ => 1) x) with hE1
  set E2 : M2' := Matrix.diagonal fun y => star (corrT (decide (k1 = 0)) (decide (k2 = 0))
      (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2)
      (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) (fun _ => 1) y) with hE2
  set r1 := rowAxis (rdSide (s1 2) j1) (axis (s1 2)) with hr1
  set r2 := rowAxis (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2)
      (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) with hr2
  have hKa : (jsem4 sem meets s1 (.inl ⟨2, rd (s1 2)⟩)).K j1 = onWay4 2 (κ1 • Matrix.vecMulVec y1 r1) :=
    congrArg (onWay4 2) hK1
  have hKb : (jsem4 sem meets (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1))
      (.inl ⟨3, rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)⟩)).K j2 =
      onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) :=
    congrArg (onWay4 3) hK2
  have hMca : (jsem4 sem meets s1 (meetCA s1 hc.1)).K k1 = meetK4 0 2 (decide (k1 = 0)) := rfl
  have hMtb : (jsem4 sem meets s1 (meetTB s1 hc.2)).K k2 = meetK4 1 3 (decide (k2 = 0)) := rfl
  have hc' : onWay4 1 E2 * onWay4 0 E1 = APFTarget.kron (APFTarget.kron E1 E2) (1 : M4) := by
    rw [onWay4_one, onWay4_zero, kron_mulG, kron_mulG, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hr' : onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) * onWay4 2 (κ1 • Matrix.vecMulVec y1 r1) =
      APFTarget.kron (1 : M4) (APFTarget.kron (κ1 • Matrix.vecMulVec y1 r1) (κ2 • Matrix.vecMulVec y2 r2)) := by
    rw [onWay4_three, onWay4_two, kron_mulG, kron_mulG, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  set Yv : Fin 2 × Fin 2 → ℂ := fun p => y1 p.1 * y2 p.2 with hYv
  set rv : Fin 2 × Fin 2 → ℂ := fun q => r1 q.1 * r2 q.2 with hrv
  refine ⟨(cc * (κ1 * κ2)) • (APFTarget.kron E1 E2 * Matrix.of fun x x' => ∑ h, ∑ h',
      rv h * meetPairs (decide (k1 = 0)) (decide (k2 = 0)) (x, h) (x', h') * R h'), vecMulVec Yv φ, ?_⟩
  rw [show leafKM (succTree sem meets rd rdSide axis corr s1 hc) l = _ from e3]
  erw [e4, e5, e6]
  erw [hcc]
  erw [hKa, hKb, hMca, hMtb]
  have hasm : cc • (onWay4 1 E2 * onWay4 0 E1) * onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) *
      onWay4 2 (κ1 • Matrix.vecMulVec y1 r1) * meetK4 1 3 (decide (k2 = 0)) * meetK4 0 2 (decide (k1 = 0)) *
      APFTarget.kron (1 : M4) (vecMulVec R φ) =
      (cc * (κ1 * κ2)) • (APFTarget.kron (APFTarget.kron E1 E2) (1 : M4) *
        (APFTarget.kron (1 : M4) (vecMulVec Yv rv) * meetPairs (decide (k1 = 0)) (decide (k2 = 0)) *
          APFTarget.kron (1 : M4) (vecMulVec R φ))) := by
    have hk1 : APFTarget.kron (1 : M4) ((κ1 * κ2) • vecMulVec Yv rv) =
        (κ1 * κ2) • APFTarget.kron (1 : M4) (vecMulVec Yv rv) := by
      ext p q; simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]; ring
    have h1 : onWay4 1 E2 * onWay4 0 E1 * onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) *
        onWay4 2 (κ1 • Matrix.vecMulVec y1 r1) * meetK4 1 3 (decide (k2 = 0)) * meetK4 0 2 (decide (k1 = 0)) *
        APFTarget.kron (1 : M4) (vecMulVec R φ) =
        (κ1 * κ2) • (APFTarget.kron (APFTarget.kron E1 E2) (1 : M4) *
          (APFTarget.kron (1 : M4) (vecMulVec Yv rv) * meetPairs (decide (k1 = 0)) (decide (k2 = 0)) *
            APFTarget.kron (1 : M4) (vecMulVec R φ))) := by
      calc _ = (onWay4 1 E2 * onWay4 0 E1) * (onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) *
            onWay4 2 (κ1 • Matrix.vecMulVec y1 r1)) * (meetK4 1 3 (decide (k2 = 0)) * meetK4 0 2 (decide (k1 = 0))) *
            APFTarget.kron (1 : M4) (vecMulVec R φ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hc', hr', meet_pair, kron_smul_smul, kron_vecMulVec, hk1]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    simp only [Matrix.smul_mul]
    rw [h1, smul_smul]
  rw [hasm, contract_kron, kron_mulG, Matrix.one_mul, smul_kron_left]

end Leaves

section Retries

variable {S : Type} {A : S → Type}

theorem resIn_iso (w : Fin 2 × Fin 2 → ℂ) : (resIn w)ᴴ * resIn w = ((startWeight w : ℝ) : ℂ) • (1 : M4) := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp only [Matrix.conjTranspose_apply, resIn, Matrix.of_apply, if_true, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hy : y = y'
    · subst hy
      simp only [if_true, mul_one, startWeight, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    · simp [hy]
  · intro y0 _ hy0
    simp [resIn, hy0]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- Every leaf of the retries is a product: a map on the carriers beside a map on the helpers. -/
theorem retry_product_leaves (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x)))) :
    ∀ (N : ℕ) (s : Fin 4 → S), ProductLeaves (retryTree sem meets prep rd rdSide axis corr N s) := by
  intro N
  induction N with
  | zero =>
    intro s l
    exact APFOne.ChainThm.done_product (Bt := JAct4 A meets) (isem := jsem4 sem meets) s l
  | succ N ih =>
    intro s l
    obtain ⟨s1, l2, A0, ⟨l1, hA0, hend⟩, e1⟩ := leaf_graftM (prep s) _ l
    subst hend
    obtain ⟨Kh, hKh, hsucc⟩ := hprep s l1
    rcases leaf_diteM _ _ _ l2 with ⟨hc, l3, e2⟩ | ⟨hc, l3, e2⟩
    · obtain ⟨φ, hφ⟩ := rank_one_of_cols Kh _ (hsucc hc)
      obtain ⟨A', B', hAB⟩ := succ_leaf_product sem meets rd rdSide axis corr hrd hcorr _ hc l3
        (flatRes (fun _ => 1) (fun _ => 1)) φ
      refine ⟨A', B', ?_⟩
      rw [show leafKM (retryTree sem meets prep rd rdSide axis corr (N + 1) s) l = _ from e1, e2, ← hA0, hKh, hφ]
      exact hAB
    · obtain ⟨A', B', hAB⟩ := ih (leafEndM (prep s) l1) l3
      refine ⟨A' * 1, B' * Kh, ?_⟩
      rw [show leafKM (retryTree sem meets prep rd rdSide axis corr (N + 1) s) l = _ from e1, e2, ← hA0, hKh, hAB,
        kron_mulG]

/-- The retries end where a condition holds, when prep and the rest of a try, from where it holds, end where it
holds. -/
theorem retry_ends (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (Inv : (Fin 4 → S) → Prop)
    (hprepInv : ∀ s, Inv s → EndsIn Inv (prep s))
    (hsuccInv : ∀ s1 (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true), Inv s1 →
      EndsIn Inv (succTree sem meets rd rdSide axis corr s1 hc)) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → EndsIn Inv (retryTree sem meets prep rd rdSide axis corr N s) := by
  intro N
  induction N with
  | zero => intro s hs _; exact hs
  | succ N ih =>
    intro s hs
    refine APFOne.ChainThm.graft_ends Inv (prep s) _ (fun l => ?_)
    have h1 := hprepInv s hs l
    split
    · exact hsuccInv _ _ h1
    · exact ih _ h1

theorem entry_le_weight (v : Fin 2 × Fin 2 → ℂ) (i j : Fin 2 × Fin 2) :
    ‖v i‖ * ‖v j‖ ≤ startWeight v := by
  have hi : ‖v i‖ ^ 2 ≤ startWeight v := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (f := fun ab => Complex.normSq (v ab)) (fun ab _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i)
  have hj : ‖v j‖ ^ 2 ≤ startWeight v := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (f := fun ab => Complex.normSq (v ab)) (fun ab _ => Complex.normSq_nonneg _)
      (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]

theorem cz_conj_entry (ρ : M4) (i j : Fin 2 × Fin 2) : ‖(czM * ρ * czMᴴ) i j‖ = ‖ρ i j‖ := by
  rw [czM, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply, norm_mul]
  have hz : ∀ y : Fin 2 × Fin 2, ‖(if y.1 = 1 ∧ y.2 = 1 then (-1 : ℂ) else 1)‖ = 1 := by
    intro y; split_ifs <;> simp
  rw [hz i, norm_star, hz j]
  ring

/-- **The retries near CZ from every start of the helpers.** On every v vᴴ, from every start w, each entry of the
carriers' channel of N tries differs from `|w|²` times CZ v vᴴ CZᴴ by at most twice `(1 - q) ^ N` times the two
weights. -/
theorem retry_nearR (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (q : ℝ) (hq1 : q ≤ 1)
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v)
    (N : ℕ) (s0 : Fin 4 → S) :
    NearR (2 * (1 - q) ^ N) (retryTree sem meets prep rd rdSide axis corr N s0) czM := by
  intro w v i j
  set t := retryTree sem meets prep rd rdSide axis corr N s0 with ht
  have hform : ∀ x : Fin (leafNM t) × (Fin 2 × Fin 2),
      ∃ (c : ℂ) (b : Bool), readOut x.2 * leafKM t x.1 * resIn w = c • (if b then czM else 1) :=
    fun x => retry_leaf_form sem meets prep rd rdSide axis corr hprep hrd hax hcorr N s0 w x.1 x.2
  choose c b hcb using hform
  set ρ : M4 := vecMulVec v (star v) with hρ
  have hX : ∀ x, (if b x then czM else (1 : M4))ᴴ * (if b x then czM else 1) = 1 := by
    intro x; split_ifs
    · exact czM_unitary
    · simp
  -- the total weight
  have htot : (∑ x, Complex.normSq (c x) : ℝ) = startWeight w := by
    have hs : ∑ x : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut x.2 * leafKM t x.1 * resIn w)ᴴ *
        (readOut x.2 * leafKM t x.1 * resIn w) = ((startWeight w : ℝ) : ℂ) • (1 : M4) := by
      rw [Fintype.sum_prod_type]
      have e : ∀ l, ∑ h, (readOut h * leafKM t l * resIn w)ᴴ * (readOut h * leafKM t l * resIn w) =
          (resIn w)ᴴ * ((leafKM t l)ᴴ * leafKM t l) * resIn w := by
        intro l
        have e2 : ∀ h, (readOut h * leafKM t l * resIn w)ᴴ * (readOut h * leafKM t l * resIn w) =
            (resIn w)ᴴ * (leafKM t l)ᴴ * ((readOut h)ᴴ * readOut h) * leafKM t l * resIn w := by
          intro h
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [Finset.sum_congr rfl (fun h _ => e2 h), ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum,
          readOut_sum, Matrix.mul_one, Matrix.mul_assoc (resIn w)ᴴ]
      rw [Finset.sum_congr rfl (fun l _ => e l), ← Matrix.sum_mul, ← Matrix.mul_sum,
        leaves_sum_oneM (jsem4_complete sem meets) t, Matrix.mul_one, resIn_iso]
    have hK : ∀ x : Fin (leafNM t) × (Fin 2 × Fin 2),
        (c x • (if b x then czM else 1))ᴴ * (c x • (if b x then czM else 1)) =
          ((Complex.normSq (c x) : ℝ) : ℂ) • (1 : M4) := by
      intro x
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.normSq_eq_conj_mul_self,
        Complex.star_def, hX]
    simp only [hcb, hK] at hs
    rw [← Finset.sum_smul] at hs
    have h00 := congrFun (congrFun hs (0, 0)) (0, 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact_mod_cast h00
  -- the weight along one
  have hone : oneWeight t w = ∑ x, if b x then 0 else Complex.normSq (c x) := by
    unfold oneWeight
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hcb x]
    split_ifs with hb
    · rw [(parts_cz _).2, map_zero]
    · rw [(parts_one _).2]
  have hF := retry_oneWeight sem meets prep rd rdSide axis corr hprep hrd hax hcorr q hq1 hq N s0 w
  rw [hone] at hF
  -- the channel
  have hch : chanW t w ρ - ((startWeight w : ℝ) : ℂ) • (czM * ρ * czMᴴ) =
      ((∑ x, if b x then 0 else Complex.normSq (c x) : ℝ) : ℂ) • (ρ - czM * ρ * czMᴴ) := by
    have e1 : chanW t w ρ = ∑ x, ((Complex.normSq (c x) : ℝ) : ℂ) •
        ((if b x then czM else 1) * ρ * (if b x then czM else 1)ᴴ) := by
      unfold chanW
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hcb x, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.mul_conj]
    rw [e1, ← htot, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with hb
    · simp
    · simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      rw [smul_sub]
  rw [hch, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hF0 : 0 ≤ ∑ x, (if b x then 0 else Complex.normSq (c x)) :=
    Finset.sum_nonneg (fun x _ => by split_ifs <;> [exact le_refl _; exact Complex.normSq_nonneg _])
  rw [abs_of_nonneg hF0]
  have hE : ‖(ρ - czM * ρ * czMᴴ) i j‖ ≤ 2 * startWeight v := by
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [cz_conj_entry]
    have : ‖ρ i j‖ = ‖v i‖ * ‖v j‖ := by
      rw [hρ, vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
    rw [this]
    linarith [entry_le_weight v i j]
  have hw0 : 0 ≤ startWeight w := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hv0 : 0 ≤ startWeight v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  calc (∑ x, if b x then 0 else Complex.normSq (c x)) * ‖(ρ - czM * ρ * czMᴴ) i j‖
      ≤ ((1 - q) ^ N * startWeight w) * (2 * startWeight v) :=
        mul_le_mul hF hE (norm_nonneg _) (by positivity)
    _ = 2 * (1 - q) ^ N * startWeight w * startWeight v := by ring

end Retries

theorem nearR_mono {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J} {s : J} (t : TreeM Bt isem s)
    (g : M4) {δ1 δ2 : ℝ} (h12 : δ1 ≤ δ2) (h : NearR δ1 t g) : NearR δ2 t g := by
  intro w v i j
  have hw0 : 0 ≤ startWeight w := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hv0 : 0 ≤ startWeight v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  refine (h w v i j).trans ?_
  have := mul_le_mul_of_nonneg_right h12 (mul_nonneg hw0 hv0)
  linarith [mul_assoc δ1 (startWeight w) (startWeight v), mul_assoc δ2 (startWeight w) (startWeight v)]

section Ends

theorem step_endsIn {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J} (Inv : J → Prop) (s : J) (b : Bt s)
    (child : ∀ j : Fin (isem s b).n, TreeM Bt isem ((isem s b).next j)) (h : ∀ j, EndsIn Inv (child j)) :
    EndsIn Inv (TreeM.step s b child) :=
  fun _ => h _ _

variable {S : Type} {A : S → Type}

/-- **The rest of a try keeps a condition on the carriers alone.** The meetings leave every situation as it was and
the two reads move only the helpers; so where a condition asks only the carriers' situations, the rest of a try ends
where it holds when the corrections, from where it holds, end where it holds. -/
theorem succ_ends_of_corr (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (hcorrInv : ∀ s1 s2 m1 m2 v1 v2 s, Inv s → EndsIn Inv (corr s1 s2 m1 m2 v1 v2 s))
    (s1 : Fin 4 → S) (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true) (h1 : Inv s1) :
    EndsIn Inv (succTree sem meets rd rdSide axis corr s1 hc) := by
  refine step_endsIn Inv _ _ _ (fun k1 => step_endsIn Inv _ _ _ (fun k2 => step_endsIn Inv _ _ _
    (fun j1 => step_endsIn Inv _ _ _ (fun j2 => hcorrInv _ _ _ _ _ _ _ ?_))))

  have e0 : ∀ (x y : S) (i : Fin 4), i ≠ 2 → i ≠ 3 → Function.update (Function.update s1 2 x) 3 y i = s1 i := by
    intro x y i h2 h3
    rw [Function.update_of_ne h3, Function.update_of_ne h2]
  refine hInv s1 _ ?_ ?_ h1
  · exact (e0 ((sem (s1 2) (rd (s1 2))).next j1)
      ((sem (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)
        (rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3))).next j2) 0 (by decide) (by decide)).symm
  · exact (e0 ((sem (s1 2) (rd (s1 2))).next j1)
      ((sem (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)
        (rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3))).next j2) 1 (by decide) (by decide)).symm

end Ends

section Gate

variable {S : Type} {A : S → Type}

/-- **The CZ gate in the chaining's form.** With the retries' slots, a chance q above nought per try from every
start, and a condition that prep and the rest of a try keep: for every δ above nought and every situation where the
condition holds, some number of tries is a tree with product leaves, ending where the condition holds, near CZ with
δ on rank-one inputs from every start of the helpers. -/
theorem the_retries_are_the_chainings_CZ_gate (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v)
    (Inv : (Fin 4 → S) → Prop)
    (hprepInv : ∀ s, Inv s → EndsIn Inv (prep s))
    (hsuccInv : ∀ s1 (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true), Inv s1 →
      EndsIn Inv (succTree sem meets rd rdSide axis corr s1 hc)) :
    ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM := by
  intro δ hδ s hs
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity) (show 1 - q < 1 by linarith)
  refine ⟨retryTree sem meets prep rd rdSide axis corr N s,
    retry_product_leaves sem meets prep rd rdSide axis corr hprep hrd hcorr N s,
    retry_ends sem meets prep rd rdSide axis corr Inv hprepInv hsuccInv N s hs, ?_⟩
  exact nearR_mono _ _ (by linarith)
    (retry_nearR sem meets prep rd rdSide axis corr hprep hrd hax hcorr q hq1 hq N s)

/-- **The CZ gate, for a condition on the carriers alone.** As `the_retries_are_the_chainings_CZ_gate`, where the
condition asks only the two carriers' situations and the corrections, from where it holds, end where it holds. -/
theorem the_retries_are_the_chainings_CZ_gate_for_a_condition_on_the_carriers (sem : ∀ s, A s → Inst S)
    (meets : S → S → Bool) (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (hprepInv : ∀ s, Inv s → EndsIn Inv (prep s))
    (hcorrInv : ∀ s1 s2 m1 m2 v1 v2 s, Inv s → EndsIn Inv (corr s1 s2 m1 m2 v1 v2 s)) :
    ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM :=
  the_retries_are_the_chainings_CZ_gate sem meets prep rd rdSide axis corr hprep hrd hax hcorr q hq0 hq1 hq Inv
    hprepInv (fun s1 hc h1 => succ_ends_of_corr sem meets rd rdSide axis corr Inv hInv hcorrInv s1 hc h1)

/-- **Every unitary on rank four, with the retries as the CZ gate.** With the retries' slots and q as above, a
condition that prep and the rest of a try keep, and the one-carrier turns near each unitary from every situation
where the condition holds: for every unitary Q on the two carriers and every ε above nought, from every situation
where the condition holds, some tree's carriers' channel is less than ε from Q · Qᴴ on every matrix unit, and on
every ρ each entry is at most ε times the sum of the sizes of ρ's entries from Q ρ Qᴴ. -/
theorem every_unitary_on_rank_four_with_the_retries_as_CZ (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v)
    (Inv : (Fin 4 → S) → Prop)
    (hprepInv : ∀ s, Inv s → EndsIn Inv (prep s))
    (hsuccInv : ∀ s1 (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true), Inv s1 →
      EndsIn Inv (succTree sem meets rd rdSide axis corr s1 hc))
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (Q : M4) (hQ : APFTarget.ct Q * Q = 1) (ε : ℝ) (hε : 0 < ε) (s0 : Fin 4 → S) (h0 : Inv s0) :
    ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0,
      (∀ j l : Fin 2 × Fin 2, APFTarget.Near ε (∑ q, carrierK4 t q * Matrix.single j l 1 * (carrierK4 t q)ᴴ)
        (Q * Matrix.single j l 1 * APFTarget.ct Q)) ∧
      ∀ (ρ : M4) (i i' : Fin 2 × Fin 2),
        ‖(∑ q, carrierK4 t q * ρ * (carrierK4 t q)ᴴ - Q * ρ * APFTarget.ct Q : M4) i i'‖ ≤
          ε * ∑ a, ∑ b, ‖ρ a b‖ :=
  APFOne.ChainThm.every_unitary_on_rank_four_is_approached sem meets Inv hleft hright
    (the_retries_are_the_chainings_CZ_gate sem meets prep rd rdSide axis corr hprep hrd hax hcorr q hq0 hq1 hq Inv
      hprepInv hsuccInv) Q hQ ε hε s0 h0

end Gate

end APFSib.CZGateThm
