/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_with_corrections_near_their_mark_the_retries_are_the_chainings_CZ_gate_and_for_the_one_world_given_prep_and_readings_the_joint_fragment_meets_KProcessUnitary_on_rank_four
title: With corrections near their mark, the retries are the chaining's CZ gate; and for the one world, given prep and
 the readings, the joint fragment meets KProcessUnitary on rank four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 13:00 Pacific: "proceed with the CZ work". The builder's MSG_298 (12:35): the CZ tree's
 steps on the carriers, such as the corrections, must keep the carriers' parity on every leaf. His pass 313 (MSG_299 of
 12:50): the one-carrier gates for the one world, from trees of the clean gadget and the quarter word, which keep
 parity. This seat's retries (NOTE of 10:47) and CZ gate (NOTE of 12:36).
status: THEOREMS. Items 1 to 7 on any world and any rule of meeting, with the slots as hypotheses. Items 8 and 9 for
 the one world, with prep and the reading act as hypotheses.
statement:
 1. chan_step, step_bound: a sum over a step's leaves and the helpers' last corners is the sum over its branches of
    the same over each branch's tree, from that branch's map on the input; and a bound for each branch gives one for
    the step.
 2. onWay4_id, chan_total, unit_diag_iso, sw_iso, read_P, P_eq: a tree's read maps from a start w sum, adjoint times
    map, to |w|² · 1; the undone corrections times CZ is unitary; the rest of a try read at a last corner of the
    helpers, from a multiple of the flat resource, is a multiple of the undone corrections times CZ; and such a map is
    a start of the helpers beside it.
 3. leaf_bound: after that, a tree near D with δ' leaves an error at most δ' times the weights that reach it.
 4. succ_near: the rest of a try whose corrections' trees, where a condition on the carriers holds, are near the
    corrections with δ' (for unit axes): from a multiple u of the flat resource, where the condition holds, each
    entry of the carriers' channel differs from |u|² · CZ v vᴴ CZᴴ by at most δ' |u|² |v|².
 5. succ_leaf_product', retry_product_leaves': with corrections' trees of product leaves, every leaf of N tries is a
    product.
 6. chanW_done, retry_near_corr: from every situation where the condition holds and every start w of the helpers,
    each entry of the carriers' channel of N tries differs from |w|² · CZ v vᴴ CZᴴ by at most
    (2 (1 - q)^N + δ') |w|² |v|².
 7. the_retries_with_corrections_near_their_mark_are_the_chainings_CZ_gate: the chaining's hcz, with the corrections
    only near their mark, product leaves, and keeping the condition.
 8. diag_unit_of_norm, for_the_one_world_corrections_near_their_mark: for the one world and any rule of meeting,
    corrections' trees for every δ' above nought: grafts of the builder's one-carrier trees (pass 313) through
    chain_closure, product leaves, near the corrections where the carriers share a parity, keeping it.
 9. for_the_one_world_given_prep_and_readings_the_joint_fragment_meets_KProcessUnitary_on_rank_four: for row 173's
    sem and any rule of meeting, given prep's reset form, a chance q above nought per try from every start, the
    reading act's form with unit axes, and prep keeping the carriers' parity: at every s0 whose carriers share a
    parity, the joint fragment has a SoundRep of rank four with ProcessRep, the state clause and KProcessUnitary.
note: What is left for the one world's CZ gate is prep (its reset of the helpers to the flat resource where both
 meetings are to be had, with its chance q, acting on the helpers alone) and the reading act's form with unit axes.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_a_carrier_give_the_one_carrier_gates_so_for_the_one_world_only_the_CZ_gate_is_left_for_KProcessUnitary_on_rank_four
import Theorems.Thm_APFSib_the_retries_are_the_chainings_CZ_gate_their_leaves_are_products_they_end_where_a_condition_on_the_carriers_holds_and_come_near_CZ_from_every_start_of_the_helpers

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.ResRetryThm APFOne.Chain

namespace APFSib.NearCorrThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Step

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J} {β : Type} [AddCommMonoid β]

/-- Over a step's leaves and the helpers' last corners, a sum of anything of the read map from a given input is the
sum over its branches of the same over each branch's tree, from that branch's map on the input. -/
theorem chan_step (G : M4 → β) (s : J) (b : Bt s) (child : ∀ j : Fin (isem s b).n, TreeM Bt isem ((isem s b).next j))
    (P : Matrix W4 (Fin 2 × Fin 2) ℂ) :
    ∑ q : Fin (leafNM (TreeM.step s b child)) × (Fin 2 × Fin 2),
        G (readOut q.2 * leafKM (TreeM.step s b child) q.1 * P) =
      ∑ j, ∑ q : Fin (leafNM (child j)) × (Fin 2 × Fin 2), G (readOut q.2 * leafKM (child j) q.1 * ((isem s b).K j * P)) := by
  rw [Fintype.sum_prod_type]
  show ∑ l : Fin (∑ j, leafNM (child j)), _ = _
  rw [sum_fin_sigma]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l' _ => Finset.sum_congr rfl (fun h _ => ?_))
  have e1 : leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) = leafKM (child j) l' * (isem s b).K j := by
    simp only [leafKM]
    rw [Equiv.symm_apply_apply]
  rw [e1]
  simp only [Matrix.mul_assoc]

end Step

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem onWay4_id (i : Fin 4) : onWay4 i (1 : M2') = 1 := by
  ext x y
  simp only [onWay4, Matrix.one_apply, Matrix.of_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases hs : side4 i x = side4 i y
    · rw [if_pos hs, one_mul, if_neg]
      intro hall
      apply h
      have e : ∀ k : Fin 4, side4 k x = side4 k y := fun k => by
        by_cases hk : k = i
        · subst hk; exact hs
        · exact hall k hk
      obtain ⟨⟨c, t⟩, ⟨a, b⟩⟩ := x
      obtain ⟨⟨c', t'⟩, ⟨a', b'⟩⟩ := y
      have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
      simp only [side4] at e0 e1 e2 e3
      simp_all
    · rw [if_neg hs, zero_mul]

section Bounds

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

/-- A bound on an entry of a sum over a step's leaves and corners follows from the same bound for each branch's
tree, from that branch's map on the input. -/
theorem step_bound (F : M4 → M4) (W : M4 → ℝ) (i k : Fin 2 × Fin 2) (s : J) (b : Bt s)
    (child : ∀ j : Fin (isem s b).n, TreeM Bt isem ((isem s b).next j)) (P : Matrix W4 (Fin 2 × Fin 2) ℂ)
    (h : ∀ j, ‖(∑ q : Fin (leafNM (child j)) × (Fin 2 × Fin 2),
        F (readOut q.2 * leafKM (child j) q.1 * ((isem s b).K j * P))) i k‖ ≤
      ∑ q : Fin (leafNM (child j)) × (Fin 2 × Fin 2), W (readOut q.2 * leafKM (child j) q.1 * ((isem s b).K j * P))) :
    ‖(∑ q : Fin (leafNM (TreeM.step s b child)) × (Fin 2 × Fin 2),
        F (readOut q.2 * leafKM (TreeM.step s b child) q.1 * P)) i k‖ ≤
      ∑ q : Fin (leafNM (TreeM.step s b child)) × (Fin 2 × Fin 2),
        W (readOut q.2 * leafKM (TreeM.step s b child) q.1 * P) := by
  rw [chan_step F, chan_step W, Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => h j))

end Bounds

section Carriers

variable {S : Type} {A : S → Type}

/-- A tree's read maps from a start of the helpers sum, adjoint times map, to the start's weight times one. -/
theorem chan_total (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (w : Fin 2 × Fin 2 → ℂ) :
    ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut q.2 * leafKM t q.1 * resIn w)ᴴ *
      (readOut q.2 * leafKM t q.1 * resIn w) = ((startWeight w : ℝ) : ℂ) • (1 : M4) := by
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
    leaves_sum_oneM (jsem4_complete sem meets) t, Matrix.mul_one, APFSib.CZGateThm.resIn_iso]

theorem unit_diag_iso (g1 g2 : Fin 2 → ℂ) (h1 : ∀ x, ‖g1 x‖ = 1) (h2 : ∀ y, ‖g2 y‖ = 1) :
    (APFTarget.kron (Matrix.diagonal g1) (Matrix.diagonal g2) * czM)ᴴ *
      (APFTarget.kron (Matrix.diagonal g1) (Matrix.diagonal g2) * czM) = 1 := by
  rw [Matrix.conjTranspose_mul, kron_ctG, Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (APFTarget.kron _ _), kron_mulG]
  have e1 : Matrix.diagonal (star g1) * Matrix.diagonal g1 = 1 := diag_star_mul g1 h1
  have e2 : Matrix.diagonal (star g2) * Matrix.diagonal g2 = 1 := diag_star_mul g2 h2
  rw [e1, e2, APFSib.ResWorldThm.kron_one_one4, Matrix.one_mul, czM_unitary]

theorem sw_iso (Z : M4) (hZ : Zᴴ * Z = 1) (v : Fin 2 × Fin 2 → ℂ) : startWeight (Z *ᵥ v) = startWeight v := by
  have key : ∀ u : Fin 2 × Fin 2 → ℂ, ((startWeight u : ℝ) : ℂ) = star u ⬝ᵥ u := by
    intro u
    rw [APFOne.ChainThm.sw_cast]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl (fun h _ => mul_comm _ _)
  have h : star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hZ, Matrix.vecMul_one]
  exact_mod_cast (key _).trans (h.trans (key v).symm)

/-- The rest of a try read at a last corner of the helpers, from a multiple of the flat resource: a multiple of the
undone corrections times CZ. -/
theorem read_P (h : Fin 2 × Fin 2) (κ1 κ2 : ℂ) (y1 y2 : Fin 2 → ℂ) (s1' s2' m1 m2 : Bool) (v1 v2 c : ℂ) :
    readOut h * (onWay4 3 (κ2 • vecMulVec y2 (rowAxis m2 v2)) * (onWay4 2 (κ1 • vecMulVec y1 (rowAxis m1 v1)) *
      (meetK4 1 3 s2' * (meetK4 0 2 s1' * resIn (c • flatRes (fun _ => 1) (fun _ => 1)))))) =
    (κ1 * κ2 * y1 h.1 * y2 h.2 * (c * (1 / 4))) • (APFTarget.kron (Matrix.diagonal (corrC s1' s2' m1 v1 (fun _ => 1)))
      (Matrix.diagonal (corrT s1' s2' m2 v2 (fun _ => 1))) * czM) := by
  have hasm := assembleR h s1' s2' m1 m2 v1 v2 (flatRes (fun _ => 1) (fun _ => 1)) κ1 κ2 y1 y2 1 1
  rw [onWay4_id, onWay4_id, Matrix.mul_one, Matrix.mul_one, APFSib.ResWorldThm.kron_one_one4, Matrix.one_mul,
    cz_through_a_flat_resource, smul_smul] at hasm
  rw [resIn_smul]
  simp only [Matrix.mul_assoc, Matrix.mul_smul] at hasm ⊢
  rw [hasm, smul_smul]
  congr 1
  ring

/-- A map into the four numbers whose reading at every last corner of the helpers is a multiple of Z is the
helpers' start of those multiples beside Z. -/
theorem P_eq (P : Matrix W4 (Fin 2 × Fin 2) ℂ) (γ : Fin 2 × Fin 2 → ℂ) (Z : M4)
    (hP : ∀ h, readOut h * P = γ h • Z) : P = resIn γ * Z := by
  ext ⟨y, h⟩ y'
  have e1 := congrFun (congrFun (hP h) y) y'
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, h)] at e1
  · simp only [readOut, Matrix.of_apply, and_self, if_true, one_mul, Matrix.smul_apply, smul_eq_mul] at e1
    rw [e1, Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [resIn]
    · intro b _ hb
      simp [resIn, Ne.symm hb]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · intro b _ hb
    simp only [readOut, Matrix.of_apply]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hb (Prod.ext h1 h2)
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- **At a leaf of the rest of a try.** Where a tree is near D with δ' on rank-one inputs from every start of the
helpers, and the input read at each last corner of the helpers is a multiple of Z with D Z = CZ and Z unitary, the
error its leaves leave is at most δ' times the weights that reach them. -/
theorem leaf_bound (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (δ' : ℝ) (D Z : M4) (hZu : Zᴴ * Z = 1)
    (hDZ : D * Z = czM) (hN : NearR δ' t D) (P : Matrix W4 (Fin 2 × Fin 2) ℂ) (γ : Fin 2 × Fin 2 → ℂ)
    (hP : ∀ h, readOut h * P = γ h • Z) (v : Fin 2 × Fin 2 → ℂ) (i k : Fin 2 × Fin 2) :
    ‖(∑ q : Fin (leafNM t) × (Fin 2 × Fin 2),
        (fun X : M4 => X * vecMulVec v (star v) * Xᴴ - ((Xᴴ * X) (0, 0) (0, 0)) • (czM * vecMulVec v (star v) * czMᴴ))
          (readOut q.2 * leafKM t q.1 * P)) i k‖ ≤
      ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2),
        (fun X : M4 => δ' * startWeight v * ((Xᴴ * X) (0, 0) (0, 0)).re) (readOut q.2 * leafKM t q.1 * P) := by
  rw [P_eq P γ Z hP]
  have hX : ∀ q : Fin (leafNM t) × (Fin 2 × Fin 2), readOut q.2 * leafKM t q.1 * (resIn γ * Z) =
      (readOut q.2 * leafKM t q.1 * resIn γ) * Z := fun q => by simp only [Matrix.mul_assoc]
  simp only [hX]
  set ρ := vecMulVec v (star v) with hρ
  have htot := chan_total sem meets t γ
  have hgram : ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut q.2 * leafKM t q.1 * resIn γ * Z)ᴴ *
      (readOut q.2 * leafKM t q.1 * resIn γ * Z) = ((startWeight γ : ℝ) : ℂ) • (1 : M4) := by
    have e : ∀ q : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut q.2 * leafKM t q.1 * resIn γ * Z)ᴴ *
        (readOut q.2 * leafKM t q.1 * resIn γ * Z) =
        Zᴴ * ((readOut q.2 * leafKM t q.1 * resIn γ)ᴴ * (readOut q.2 * leafKM t q.1 * resIn γ)) * Z := by
      intro q; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun q _ => e q), ← Matrix.sum_mul, ← Matrix.mul_sum, htot, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hZu]
  have h00 : (∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut q.2 * leafKM t q.1 * resIn γ * Z)ᴴ *
      (readOut q.2 * leafKM t q.1 * resIn γ * Z)) (0, 0) (0, 0) = ((startWeight γ : ℝ) : ℂ) := by
    rw [hgram]; simp
  have eF : ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2),
      ((readOut q.2 * leafKM t q.1 * resIn γ * Z) * ρ * (readOut q.2 * leafKM t q.1 * resIn γ * Z)ᴴ -
        (((readOut q.2 * leafKM t q.1 * resIn γ * Z)ᴴ * (readOut q.2 * leafKM t q.1 * resIn γ * Z)) (0, 0) (0, 0)) •
          (czM * ρ * czMᴴ)) =
      chanW t γ (Z * ρ * Zᴴ) - ((startWeight γ : ℝ) : ℂ) • (czM * ρ * czMᴴ) := by
    have hch : ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2),
        (readOut q.2 * leafKM t q.1 * resIn γ * Z) * ρ * (readOut q.2 * leafKM t q.1 * resIn γ * Z)ᴴ =
        chanW t γ (Z * ρ * Zᴴ) := by
      unfold chanW
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Matrix.sum_apply, h00, hch]
  have eW : ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), δ' * startWeight v *
      (((readOut q.2 * leafKM t q.1 * resIn γ * Z)ᴴ * (readOut q.2 * leafKM t q.1 * resIn γ * Z)) (0, 0) (0, 0)).re =
      δ' * startWeight v * startWeight γ := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.sum_apply, h00, Complex.ofReal_re]
  rw [eF, eW]
  have hn := hN γ (Z *ᵥ v) i k
  rw [sw_iso Z hZu, APFOne.ChainThm.conj_rank_one D, Matrix.mulVec_mulVec, hDZ] at hn
  rw [hρ, APFOne.ChainThm.conj_rank_one Z v, APFOne.ChainThm.conj_rank_one czM v]
  calc _ ≤ δ' * startWeight γ * startWeight v := hn
    _ = δ' * startWeight v * startWeight γ := by ring

end Carriers

section Try

variable {S : Type} {A : S → Type}

/-- **The rest of a try with corrections near their mark.** From a multiple of the flat resource, where the readings
have their form and each corrections' tree acts on the carriers alone and is near its corrections with δ', each entry
of the carriers' channel differs from the start's weight times CZ v vᴴ CZᴴ by at most δ' times the two weights. -/
theorem succ_near (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (δ' : ℝ)
    (hN : ∀ s1 s2 m1 m2 v1 v2 s, ‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' (corr s1 s2 m1 m2 v1 v2 s)
      (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))
        (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y))))
    (s1 : Fin 4 → S) (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true) (hs1 : Inv s1) (c : ℂ)
    (v : Fin 2 × Fin 2 → ℂ) (i k : Fin 2 × Fin 2) :
    ‖(chanW (succTree sem meets rd rdSide axis corr s1 hc) (c • flatRes (fun _ => 1) (fun _ => 1))
        (vecMulVec v (star v)) -
      ((startWeight (c • flatRes (fun _ => 1) (fun _ => 1)) : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤
      δ' * startWeight (c • flatRes (fun _ => 1) (fun _ => 1)) * startWeight v := by
  choose κf yf hK using hrd
  set u := c • flatRes (fun _ => 1) (fun _ => 1) with hu
  set F : M4 → M4 := fun X => X * vecMulVec v (star v) * Xᴴ -
    ((Xᴴ * X) (0, 0) (0, 0)) • (czM * vecMulVec v (star v) * czMᴴ) with hF
  set W : M4 → ℝ := fun X => δ' * startWeight v * ((Xᴴ * X) (0, 0) (0, 0)).re with hW
  have key : ‖(∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      F (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u)) i k‖ ≤
      ∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
        W (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u) := by
    unfold succTree
    refine step_bound F W i k _ _ _ _ (fun k1 => ?_)
    refine step_bound F W i k _ _ _ _ (fun k2 => ?_)
    refine step_bound F W i k _ _ _ _ (fun j1 => ?_)
    refine step_bound F W i k _ _ _ _ (fun j2 => ?_)
    simp only [jsem4, meetCA, meetTB]
    change Fin 2 at k1 k2
    change Fin (sem (s1 2) (rd (s1 2))).n at j1
    change Fin (sem (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)
      (rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3))).n at j2
    have hn1 : ∀ x, ‖corrC (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (s1 2) j1) (axis (s1 2)) (fun _ => 1) x‖ = 1 :=
      corrC_norm _ _ _ _ _ (hax _) (fun _ => by simp)
    have hn2 : ∀ y, ‖corrT (decide (k1 = 0)) (decide (k2 = 0))
        (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2)
        (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) (fun _ => 1) y‖ = 1 :=
      corrT_norm _ _ _ _ _ (hax _) (fun _ => by simp)
    have e0 : ∀ (x y : S) (i : Fin 4), i ≠ 2 → i ≠ 3 → Function.update (Function.update s1 2 x) 3 y i = s1 i := by
      intro x y i h2 h3
      rw [Function.update_of_ne h3, Function.update_of_ne h2]
    have hInv' : Inv (Function.update (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1)) 3
        ((sem (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)
          (rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3))).next j2)) :=
      hInv s1 _ (e0 _ _ 0 (by decide) (by decide)).symm (e0 _ _ 1 (by decide) (by decide)).symm hs1
    refine leaf_bound sem meets _ δ' _ _ (unit_diag_iso _ _ hn1 hn2) (undo_corr _ _ hn1 hn2)
      (hN _ _ _ _ _ _ _ (hax _) (hax _) hInv') _
      (fun h => κf (s1 2) j1 * κf (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2 *
        yf (s1 2) j1 h.1 * yf (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2 h.2 * (c * (1 / 4)))
      (fun h => ?_) v i k
    simp only [hK]
    exact read_P h _ _ _ _ _ _ _ _ _ _ c
  have htot := chan_total sem meets (succTree sem meets rd rdSide axis corr s1 hc) u
  have e00 : (∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u)ᴴ *
        (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u)) (0, 0) (0, 0) =
      ((startWeight u : ℝ) : ℂ) := by
    rw [htot]; simp
  have hsF : ∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      F (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u) =
      chanW (succTree sem meets rd rdSide axis corr s1 hc) u (vecMulVec v (star v)) -
        ((startWeight u : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ) := by
    rw [hF, Finset.sum_sub_distrib, ← Finset.sum_smul, ← e00, Matrix.sum_apply]
    rfl
  have hsW : ∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      W (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u) =
      δ' * startWeight v * startWeight u := by
    rw [hW, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.sum_apply, e00, Complex.ofReal_re]
  rw [hsF, hsW] at key
  calc _ ≤ δ' * startWeight v * startWeight u := key
    _ = δ' * startWeight u * startWeight v := by ring

/-- Every leaf of the rest of a try whose corrections' trees have product leaves, after a rank-one reset of the
helpers, is a product. -/
theorem succ_leaf_product' (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s, ProductLeaves (corr s1 s2 m1 m2 v1 v2 s))
    (s1 : Fin 4 → S) (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true)
    (l : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc))) (R φ : Fin 2 × Fin 2 → ℂ) :
    ∃ A' B' : M4, leafKM (succTree sem meets rd rdSide axis corr s1 hc) l * APFTarget.kron (1 : M4) (vecMulVec R φ) =
      APFTarget.kron A' B' := by
  obtain ⟨k1, l4, e3⟩ := leaf_stepM _ _ _ l
  obtain ⟨k2, l5, e4⟩ := leaf_stepM _ _ _ l4
  obtain ⟨j1, l6, e5⟩ := leaf_stepM _ _ _ l5
  obtain ⟨j2, l7, e6⟩ := leaf_stepM _ _ _ l6
  change Fin 2 at k1 k2
  obtain ⟨Ac, Bc, hAc⟩ := hcorr _ _ _ _ _ _ _ l7
  obtain ⟨κ1, y1, hK1⟩ := hrd (s1 2) j1
  obtain ⟨κ2, y2, hK2⟩ := hrd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2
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
  have hr' : onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) * onWay4 2 (κ1 • Matrix.vecMulVec y1 r1) =
      APFTarget.kron (1 : M4) (APFTarget.kron (κ1 • Matrix.vecMulVec y1 r1) (κ2 • Matrix.vecMulVec y2 r2)) := by
    rw [onWay4_three, onWay4_two, kron_mulG, kron_mulG, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  set Yv : Fin 2 × Fin 2 → ℂ := fun p => y1 p.1 * y2 p.2 with hYv
  set rv : Fin 2 × Fin 2 → ℂ := fun q => r1 q.1 * r2 q.2 with hrv
  refine ⟨(κ1 * κ2) • (Ac * Matrix.of fun x x' => ∑ h, ∑ h',
      rv h * meetPairs (decide (k1 = 0)) (decide (k2 = 0)) (x, h) (x', h') * R h'), Bc * vecMulVec Yv φ, ?_⟩
  rw [show leafKM (succTree sem meets rd rdSide axis corr s1 hc) l = _ from e3]
  erw [e4, e5, e6]
  erw [hAc]
  erw [hKa, hKb, hMca, hMtb]
  have hk1 : APFTarget.kron (1 : M4) ((κ1 * κ2) • vecMulVec Yv rv) =
      (κ1 * κ2) • APFTarget.kron (1 : M4) (vecMulVec Yv rv) := by
    ext p q; simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]; ring
  have h1 : APFTarget.kron Ac Bc * onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) *
      onWay4 2 (κ1 • Matrix.vecMulVec y1 r1) * meetK4 1 3 (decide (k2 = 0)) * meetK4 0 2 (decide (k1 = 0)) *
      APFTarget.kron (1 : M4) (vecMulVec R φ) =
      (κ1 * κ2) • (APFTarget.kron Ac Bc *
        (APFTarget.kron (1 : M4) (vecMulVec Yv rv) * meetPairs (decide (k1 = 0)) (decide (k2 = 0)) *
          APFTarget.kron (1 : M4) (vecMulVec R φ))) := by
    calc _ = APFTarget.kron Ac Bc * (onWay4 3 (κ2 • Matrix.vecMulVec y2 r2) *
          onWay4 2 (κ1 • Matrix.vecMulVec y1 r1)) * (meetK4 1 3 (decide (k2 = 0)) * meetK4 0 2 (decide (k1 = 0))) *
          APFTarget.kron (1 : M4) (vecMulVec R φ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hr', meet_pair, APFSib.CZGateThm.kron_smul_smul, APFSib.CZGateThm.kron_vecMulVec, hk1]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, APFSib.CZGateThm.contract_kron, kron_mulG, APFSib.CZGateThm.smul_kron_left]

/-- Every leaf of N tries whose corrections' trees have product leaves is a product. -/
theorem retry_product_leaves' (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s, ProductLeaves (corr s1 s2 m1 m2 v1 v2 s)) :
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
    · obtain ⟨φ, hφ⟩ := APFSib.CZGateThm.rank_one_of_cols Kh _ (hsucc hc)
      obtain ⟨A', B', hAB⟩ := succ_leaf_product' sem meets rd rdSide axis corr hrd hcorr _ hc l3
        (flatRes (fun _ => 1) (fun _ => 1)) φ
      refine ⟨A', B', ?_⟩
      rw [show leafKM (retryTree sem meets prep rd rdSide axis corr (N + 1) s) l = _ from e1, e2, ← hA0, hKh, hφ]
      exact hAB
    · obtain ⟨A', B', hAB⟩ := ih (leafEndM (prep s) l1) l3
      refine ⟨A' * 1, B' * Kh, ?_⟩
      rw [show leafKM (retryTree sem meets prep rd rdSide axis corr (N + 1) s) l = _ from e1, e2, ← hA0, hKh, hAB,
        kron_mulG]

theorem chanW_done (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S) (w : Fin 2 × Fin 2 → ℂ)
    (ρ : M4) : chanW (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s) w ρ = ((startWeight w : ℝ) : ℂ) • ρ := by
  rw [APFOne.ChainThm.chanW_of_products (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s)
    (fun _ => 1) (fun _ => 1) (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact APFOne.ChainThm.kron_one_one4.symm)]
  show ∑ _l : Fin 1, _ = _
  simp

/-- **N tries with corrections near their mark.** With the slots of the tries, a chance q per try from every start,
a condition on the carriers alone that prep keeps, and corrections' trees near the corrections with δ' where the
condition holds: from every situation where it holds and every start w of the helpers, on every v vᴴ, each entry of
the carriers' channel of N tries differs from |w|² · CZ v vᴴ CZᴴ by at most (2 (1 - q)^N + δ') |w|² |v|². -/
theorem retry_near_corr (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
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
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (hprepInv : ∀ s, Inv s → EndsIn Inv (prep s))
    (δ' : ℝ) (hδ' : 0 ≤ δ')
    (hN : ∀ s1 s2 m1 m2 v1 v2 s, ‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' (corr s1 s2 m1 m2 v1 v2 s)
      (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))
        (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y))))
    (q : ℝ) (hq1 : q ≤ 1)
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ (w v : Fin 2 × Fin 2 → ℂ) (i k : Fin 2 × Fin 2),
      ‖(chanW (retryTree sem meets prep rd rdSide axis corr N s) w (vecMulVec v (star v)) -
        ((startWeight w : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤
        (2 * (1 - q) ^ N + δ') * startWeight w * startWeight v := by
  choose Kh hKh hsucc using hprep
  have hE : ∀ (v : Fin 2 × Fin 2 → ℂ) (i k : Fin 2 × Fin 2),
      ‖(vecMulVec v (star v) - czM * vecMulVec v (star v) * czMᴴ) i k‖ ≤ 2 * startWeight v := by
    intro v i k
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [APFSib.CZGateThm.cz_conj_entry]
    have : ‖vecMulVec v (star v) i k‖ = ‖v i‖ * ‖v k‖ := by
      rw [vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
    rw [this]
    linarith [APFSib.CZGateThm.entry_le_weight v i k]
  have h1q : 0 ≤ 1 - q := by linarith
  intro N
  induction N with
  | zero =>
    intro s _ w v i k
    show ‖(chanW (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s) w (vecMulVec v (star v)) -
      ((startWeight w : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤ _
    rw [chanW_done, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (APFOne.ChainThm.sw_nonneg w)]
    have hw0 := APFOne.ChainThm.sw_nonneg w
    have hv0 := APFOne.ChainThm.sw_nonneg v
    calc startWeight w * ‖(vecMulVec v (star v) - czM * vecMulVec v (star v) * czMᴴ) i k‖ ≤
        startWeight w * (2 * startWeight v) := mul_le_mul_of_nonneg_left (hE v i k) hw0
      _ ≤ (2 * (1 - q) ^ 0 + δ') * startWeight w * startWeight v := by
        rw [pow_zero]; nlinarith [mul_nonneg hw0 hv0, mul_nonneg hδ' (mul_nonneg hw0 hv0)]
  | succ N ih =>
    intro s hs w v i k
    show ‖(chanW (graftM (prep s) (fun s1 => if h : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
      succTree sem meets rd rdSide axis corr s1 h else retryTree sem meets prep rd rdSide axis corr N s1)) w
        (vecMulVec v (star v)) - ((startWeight w : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤ _
    rw [APFOne.ChainThm.chanW_graft (prep s) _ (fun _ => 1) (Kh s) (hKh s) w]
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    have htw : ∑ l, startWeight (Kh s l *ᵥ w) = startWeight w := by
      have := APFOne.ChainThm.weights_total (jsem4_complete sem meets) (prep s) (fun _ => 1) (Kh s) (hKh s)
        (Pi.single (0, 0) 1) w
      simp only [Matrix.one_mulVec, APFOne.ChainThm.sw_single, mul_one] at this
      exact this
    rw [← htw, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ l, ‖(chanW ((fun s1 => if h : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
        succTree sem meets rd rdSide axis corr s1 h else retryTree sem meets prep rd rdSide axis corr N s1)
          (leafEndM (prep s) l)) (Kh s l *ᵥ w) (vecMulVec v (star v)) -
        ((startWeight (Kh s l *ᵥ w) : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤
        δ' * startWeight (Kh s l *ᵥ w) * startWeight v +
          2 * (1 - q) ^ N * (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
            meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
              else startWeight (Kh s l *ᵥ w)) * startWeight v := by
      intro l
      dsimp only
      have hl := hprepInv s hs l
      by_cases hc : meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true
      · rw [dif_pos hc, if_pos hc]
        obtain ⟨c, hcv⟩ := hsucc s l hc w
        rw [hcv]
        have := succ_near sem meets rd rdSide axis corr hrd hax Inv hInv δ' hN _ hc hl c v i k
        linarith
      · rw [dif_neg hc, if_neg hc]
        have := ih (leafEndM (prep s) l) hl (Kh s l *ᵥ w) v i k
        linarith
    refine (Finset.sum_le_sum (fun l _ => hb l)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, htw]
    have hfail : ∑ l, (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
          else startWeight (Kh s l *ᵥ w)) ≤ (1 - q) * startWeight w := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun l _ => ?_))) (hq s w)
      split_ifs
      · rfl
      · rw [hKh, kron1_resIn, colWeight_resIn]
    have hv0 := APFOne.ChainThm.sw_nonneg v
    have hpow : 0 ≤ 2 * (1 - q) ^ N := by positivity
    calc δ' * startWeight w * startWeight v + 2 * (1 - q) ^ N * (∑ l, (if meets (leafEndM (prep s) l 0)
          (leafEndM (prep s) l 2) = true ∧ meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
            else startWeight (Kh s l *ᵥ w))) * startWeight v ≤
        δ' * startWeight w * startWeight v + 2 * (1 - q) ^ N * ((1 - q) * startWeight w) * startWeight v := by
          gcongr
      _ = (2 * (1 - q) ^ (N + 1) + δ') * startWeight w * startWeight v := by ring

end Try

section Gate

variable {S : Type} {A : S → Type}

/-- **The CZ gate with corrections near their mark.** With the tries' slots and a chance q above nought per try from
every start; a condition on the two carriers alone that prep keeps; and, for every δ' above nought, corrections'
trees with product leaves that, where the condition holds, are near the corrections with δ' (for unit axes) and keep
it: for every δ above nought and every situation where the condition holds, some number of tries is a tree with
product leaves, ending where the condition holds, NearR δ to CZ. This is the chaining's hcz. -/
theorem the_retries_with_corrections_near_their_mark_are_the_chainings_CZ_gate (sem : ∀ s, A s → Inst S)
    (meets : S → S → Bool) (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (hprepInv : ∀ s, Inv s → EndsIn Inv (prep s))
    (hcorrs : ∀ δ' : ℝ, 0 < δ' → ∃ corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s,
        TreeM (JAct4 A meets) (jsem4 sem meets) s,
      (∀ s1 s2 m1 m2 v1 v2 s, ProductLeaves (corr s1 s2 m1 m2 v1 v2 s)) ∧
      (∀ s1 s2 m1 m2 v1 v2 s, ‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' (corr s1 s2 m1 m2 v1 v2 s)
        (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))
          (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)))) ∧
      (∀ s1 s2 m1 m2 v1 v2 s, Inv s → EndsIn Inv (corr s1 s2 m1 m2 v1 v2 s))) :
    ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM := by
  intro δ hδ s hs
  obtain ⟨corr, hcl, hcn, hci⟩ := hcorrs (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) (show 1 - q < 1 by linarith)
  refine ⟨retryTree sem meets prep rd rdSide axis corr N s,
    retry_product_leaves' sem meets prep rd rdSide axis corr hprep hrd hcl N s,
    APFSib.CZGateThm.retry_ends sem meets prep rd rdSide axis corr Inv hprepInv
      (fun s1 hc h1 => APFSib.CZGateThm.succ_ends_of_corr sem meets rd rdSide axis corr Inv hInv hci s1 hc h1) N s hs,
    ?_⟩
  have hn : NearR (2 * (1 - q) ^ N + δ / 2) (retryTree sem meets prep rd rdSide axis corr N s) czM :=
    fun w v i j => retry_near_corr sem meets prep rd rdSide axis corr hprep hrd hax Inv hInv hprepInv (δ / 2)
      (by positivity) hcn q hq1 hq N s hs w v i j
  exact APFSib.CZGateThm.nearR_mono _ _ (by linarith) hn

end Gate

section TheOneWorld

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem diag_unit_of_norm (g : Fin 2 → ℂ) (hg : ∀ x, ‖g x‖ = 1) :
    (Matrix.diagonal fun x => star (g x))ᴴ * Matrix.diagonal (fun x => star (g x)) = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply, star_star]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hg x]
  simp

/-- **For the one world, corrections near their mark.** With the clean gadget and the quarter word as instruments 0
and 2, for any rule of meeting and every δ' above nought, there are corrections' trees with product leaves which,
where the two carriers share a parity, are near the corrections with δ' for every pair of unit axes, and keep the
carriers' parity. They are grafts of the builder's one-carrier trees (row 193, pass 313). -/
theorem for_the_one_world_corrections_near_their_mark (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s : Fin 4 → Sit,
        TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
      (∀ s1 s2 m1 m2 v1 v2 s, ProductLeaves (corr s1 s2 m1 m2 v1 v2 s)) ∧
      (∀ s1 s2 m1 m2 v1 v2 s, ‖v1‖ = 1 → ‖v2‖ = 1 → APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 →
        NearR δ' (corr s1 s2 m1 m2 v1 v2 s)
          (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))
            (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)))) ∧
      (∀ s1 s2 m1 m2 v1 v2 s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 →
        EndsIn (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
          (corr s1 s2 m1 m2 v1 v2 s)) := by
  set Inv : (Fin 4 → Sit) → Prop := fun s => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 with hInvd
  obtain ⟨hl, hr⟩ := APFOne.LiftThm.gates_on_one_carrier sem meets (fun _ b => bif b then (2 : Fin 4) else 0) Inv
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 0 _) 0).2.2 = APFOne.Parity.par ((Function.update s 0 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 0) b j]
      exact hs)
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 1 _) 0).2.2 = APFOne.Parity.par ((Function.update s 1 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 1) b j]
      exact hs)
    (fun x V hV ε hε => APFOne.LiftThm.the_gadget_and_quarter_word_alone_come_near_every_unitary sem h0 h2 x V hV ε hε)
  set Fam : Set M4 := {g | (∃ V : M2', Vᴴ * V = 1 ∧ g = APFTarget.kron V 1) ∨
    (∃ V : M2', Vᴴ * V = 1 ∧ g = APFTarget.kron 1 V)} with hFam
  have hgate : ∀ g ∈ Fam, gᴴ * g = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧
        NearR δ t g := by
    rintro g (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩)
    · exact ⟨APFOne.ChainThm.kron_left_unitary V hV, fun δ hδ s hs => hl V hV δ hδ s hs⟩
    · exact ⟨APFOne.ChainThm.kron_right_unitary V hV, fun δ hδ s hs => hr V hV δ hδ s hs⟩
  have hcl := APFOne.ChainThm.chain_closure (jsem4_complete sem meets) Inv Fam hgate
  have hex : ∀ (s1 s2 m1 m2 : Bool) (v1 v2 : ℂ) (s : Fin 4 → Sit),
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeaves t ∧
        (‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' t
          (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))
            (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)))) ∧
        (Inv s → EndsIn Inv t) := by
    intro s1 s2 m1 m2 v1 v2 s
    by_cases h : ‖v1‖ = 1 ∧ ‖v2‖ = 1 ∧ Inv s
    · obtain ⟨hv1, hv2, hs⟩ := h
      have hn1 : ∀ x, ‖corrC s1 s2 m1 v1 (fun _ => 1) x‖ = 1 := corrC_norm _ _ _ _ _ hv1 (fun _ => by simp)
      have hn2 : ∀ y, ‖corrT s1 s2 m2 v2 (fun _ => 1) y‖ = 1 := corrT_norm _ _ _ _ _ hv2 (fun _ => by simp)
      have hmem : APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))
          (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) ∈ Submonoid.closure Fam := by
        have e : APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))
            (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) =
            APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x)) (1 : M2') *
              APFTarget.kron (1 : M2') (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) := by
          rw [kron_mulG, Matrix.mul_one, Matrix.one_mul]
        rw [e]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl ⟨_, diag_unit_of_norm _ hn1, rfl⟩))
          (Submonoid.subset_closure (Or.inr ⟨_, diag_unit_of_norm _ hn2, rfl⟩))
      obtain ⟨t, hp, he, hn⟩ := (hcl _ hmem).2 δ' hδ' s hs
      exact ⟨t, hp, fun _ _ _ => hn, fun _ => he⟩
    · refine ⟨.done s, APFOne.ChainThm.done_product s, fun hv1 hv2 hs => absurd ⟨hv1, hv2, hs⟩ h,
        fun hs _ => hs⟩
  choose corr hp hn he using hex
  exact ⟨corr, hp, hn, he⟩

/-- **For the one world, given the tries' prep and readings, the joint fragment meets KProcessUnitary on rank
four.** Row 173's sem, with the one world's four raw instruments. For any rule of meeting, any prep, reading act,
sides and axes with: prep's reset form (every leaf acts on the helpers alone, and where both meetings are to be had
takes every start to a multiple of the flat resource); a chance q above nought per try from every start; the
readings' form with unit axes; and prep keeping the carriers' parity: for every s0 whose carriers share a parity,
the joint fragment at s0 has a SoundRep of rank four with ProcessRep, the state clause and KProcessUnitary. -/
theorem for_the_one_world_given_prep_and_readings_the_joint_fragment_meets_KProcessUnitary_on_rank_four :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ (meets : Sit → Sit → Bool)
        (prep : ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
        (rd : Sit → Fin 4) (rdSide : ∀ x : Sit, Fin (sem x (rd x)).n → Bool) (axis : Sit → ℂ),
      (∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
        ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
          ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1))) →
      (∀ (x : Sit) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
        (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x))) →
      (∀ x, ‖axis x‖ = 1) →
      ∀ q : ℝ, 0 < q → q ≤ 1 →
      (∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (leafNM (prep s)),
        (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
            meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
          else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v) →
      (∀ s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 →
        EndsIn (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2) (prep s)) →
      ∀ s0 : Fin 4 → Sit, APFOne.Parity.par (s0 0).2.2 = APFOne.Parity.par (s0 1).2.2 →
        ∃ R : APFTarget.SoundRep (APFSib.JointFrag.jointFragment sem meets s0), R.n = 4 ∧
          APFTarget.ProcessRep R (APFSib.JointFrag.jointProcs sem meets s0) ∧
          (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
            ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
          APFTarget.KProcessUnitary R (APFSib.JointFrag.jointProcs sem meets s0) := by
  obtain ⟨sem, h0, h1, h2, h3, H⟩ :=
    APFOne.LiftThm.for_the_one_world_given_trees_near_CZ_the_joint_fragment_meets_KProcessUnitary_on_rank_four
  refine ⟨sem, h0, h1, h2, h3, fun meets prep rd rdSide axis hprep hrd hax q hq0 hq1 hq hprepInv s0 hs0 => ?_⟩
  refine H meets ?_ s0 hs0
  exact the_retries_with_corrections_near_their_mark_are_the_chainings_CZ_gate sem meets prep rd rdSide axis
    hprep hrd hax q hq0 hq1 hq (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
    (fun s s' e0 e1 hs => by show APFOne.Parity.par (s' 0).2.2 = APFOne.Parity.par (s' 1).2.2; rw [← e0, ← e1]; exact hs)
    hprepInv (fun δ' hδ' => for_the_one_world_corrections_near_their_mark sem h0 h2 meets δ' hδ')

end TheOneWorld

end APFSib.NearCorrThm
