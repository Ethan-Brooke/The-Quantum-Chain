/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_tried_again_where_the_helpers_do_not_come_home_N_tries_of_the_CZ_resource_tree_give_the_carriers_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q
title: Tried again where the helpers do not come home, N tries of the CZ resource tree give the carriers CZ with a
 weight at least one less the Nth power of one less q
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 10:36 Pacific: "Proceed", to this seat's report after its NOTE of 10:33 (next: the meeting rule in
 the resource tree, and the count bound for N tries with fresh helpers). This seat's resource tree and its theorems
 (NOTE of 10:19) and its CZ resource (NOTE of 10:07). The builder's MSG_288 (10:28).
status: THEOREMS, on any world and any rule of meeting, with the slots' matrices and the tries' weights as
 hypotheses.
statement:
 1. sum_fin_sigma, sum_graftM, sum_leaves_dite: sums over the leaves of a grafted tree and of a tree chosen by a
    condition.
 2. assembleR, success_leaf: from the flat resource, every leaf of the rest of a try gives the carriers a multiple
    of CZ.
 3. czM_00, czM_11, parts_cz, parts_one, colWeight_resIn, part_form: a multiple of CZ or of one, its parts and its
    channel.
 4. retry_leaf_form: where every leaf of prep acts on the helpers alone and, where it ends with both meetings,
    takes every start of the helpers to a multiple of the flat resource: from every start, every carriers' map of up
    to N tries is a multiple of CZ or of one.
 5. retry_oneWeight: where prep, from every start, ends without both meetings with weight at most (1 - q) times the
    start's, up to N tries leave along one at most (1 - q)^N times the start's weight.
 6. colWeight_eq, colWeights_sum, fail_bound_of_success_bound: the weights of a tree's leaves sum to the start's,
    so a success weight of at least q gives that failure bound.
 7. retries_act_on_the_carriers_as_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q: from the
    helpers at both sides, there is p with 1 - (1 - q)^N ≤ p ≤ 1 and the carriers' channel p · CZ ρ CZᴴ +
    (1 - p) · ρ, for every ρ.
 8. retries_come_as_near_to_CZ_on_the_carriers_as_one_likes: with q above nought, for every ε above nought some N
    gives p ≥ 1 - ε.
 9. one_try_is_the_resource_tree: one try with nothing after it is the resource tree of 10:19. oneWorldMeets_iff:
    the one world's rule asks one context and one place.
 10. star_mul_unit, frame_fix, flip_a_flat, flip_b_flat, diag_flat: a flip of either helper, or diagonals on both,
    keep the resource flat with unit phases; and diagonals on the two helpers alone bring every flat resource with
    unit phases back to flatRes 1 1. So a monomial frame on the walked helpers is undone in place, with no turn.
note: The hypotheses are the slots' matrices and q. prep is asked to reset the helpers, taking every start to the
 resource where it succeeds; that the one world's prep does so with a chance q above nought per try is the builder's
 reachability (MSG_288), not typed here. The reading's form is read from xread_reading_shape and not typed here. A
 failed try is dropped, the carriers untouched; each try is asked to have fresh helpers at hand. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingRuleOfOnePlaceAndOneContextTriesOfTheCZResourceTreeRetriedWhereTheHelpersDoNotComeHomeAndThePartsAndWeightsAlongOneAndCZ
import Theorems.Thm_APFSib_with_its_slots_exact_the_CZ_resource_tree_acts_on_the_two_carriers_as_CZ_with_a_weight_p_and_otherwise_leaves_them_as_they_were

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry

namespace APFSib.ResRetryThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Sums

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J}
  {β : Type} [AddCommMonoid β]

theorem sum_fin_sigma {k : ℕ} (n : Fin k → ℕ) (f : Fin (∑ j, n j) → β) :
    ∑ l, f l = ∑ j, ∑ l' : Fin (n j), f (finSigmaFinEquiv ⟨j, l'⟩) :=
  (Fintype.sum_equiv (finSigmaFinEquiv (n := n)) (fun x => f (finSigmaFinEquiv x)) f (fun _ => rfl)).symm.trans
    (Fintype.sum_sigma (fun x : (j : Fin k) × Fin (n j) => f (finSigmaFinEquiv x)))

/-- A sum over the leaves of a grafted tree is a sum over the first tree's leaves of sums over the leaves of what
is set at each end. -/
theorem sum_graftM {s : J} (t : TreeM B isem s) (k : ∀ s', TreeM B isem s') (Φ : Matrix ι ι ℂ → β) :
    ∑ l, Φ (leafKM (graftM t k) l) =
      ∑ l1, (fun (x : J) (L : Matrix ι ι ℂ) => ∑ l2 : Fin (leafNM (k x)), Φ (leafKM (k x) l2 * L))
        (leafEndM t l1) (leafKM t l1) := by
  induction t generalizing Φ with
  | done s =>
    show ∑ l, Φ (leafKM (k s) l) = ∑ l1 : Fin 1, ∑ l2 : Fin (leafNM (k s)), Φ (leafKM (k s) l2 * 1)
    simp
  | step s b child ih =>
    show ∑ l : Fin (∑ j, leafNM (graftM (child j) k)), Φ (leafKM (TreeM.step s b (fun j => graftM (child j) k)) l) =
      ∑ l1 : Fin (∑ j, leafNM (child j)), _
    rw [sum_fin_sigma, sum_fin_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : ∀ l', leafKM (TreeM.step s b (fun j => graftM (child j) k)) (finSigmaFinEquiv ⟨j, l'⟩) =
        leafKM (graftM (child j) k) l' * (isem s b).K j := by
      intro l'
      simp only [leafKM]
      rw [Equiv.symm_apply_apply]
    simp only [e1]
    rw [ih j (fun M => Φ (M * (isem s b).K j))]
    refine Finset.sum_congr rfl (fun l1 _ => ?_)
    have e2 : leafEndM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l1⟩) = leafEndM (child j) l1 := by
      simp only [leafEndM]
      rw [Equiv.symm_apply_apply]
    have e3 : leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l1⟩) = leafKM (child j) l1 * (isem s b).K j := by
      simp only [leafKM]
      rw [Equiv.symm_apply_apply]
    simp only [e3, Matrix.mul_assoc]
    exact (congrArg (fun x => ∑ l2 : Fin (leafNM (k x)), Φ (leafKM (k x) l2 * (leafKM (child j) l1 *
      (isem s b).K j))) e2).symm

/-- A sum over the leaves of a tree chosen by a condition. -/
theorem sum_leaves_dite (p : Prop) [Decidable p] {s : J} (t : p → TreeM B isem s) (u : ¬p → TreeM B isem s)
    (Φ : Matrix ι ι ℂ → β) :
    ∑ l, Φ (leafKM (if hp : p then t hp else u hp) l) =
      if hp : p then ∑ l, Φ (leafKM (t hp) l) else ∑ l, Φ (leafKM (u hp) l) := by
  by_cases hp : p
  · rw [dif_pos hp, dif_pos hp]
  · rw [dif_neg hp, dif_neg hp]

end Sums

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Paths

/-- One path of the rest of a try, each piece its matrix, from any start of the helpers, read at their last
corners. -/
theorem assembleR (h : Fin 2 × Fin 2) (s1 s2 m1 m2 : Bool) (v1 v2 : ℂ) (R : Fin 2 × Fin 2 → ℂ) (κ1 κ2 : ℂ)
    (y1 y2 : Fin 2 → ℂ) (E1 E2 : M2') :
    readOut h * (onWay4 1 E2 * onWay4 0 E1) *
        onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)) * onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1)) *
        meetK4 1 3 s2 * meetK4 0 2 s1 * resIn R =
      (κ1 * κ2 * y1 h.1 * y2 h.2) • (APFTarget.kron E1 E2 *
        (readHelpers m1 v1 m2 v2 * meetPairs s1 s2 * resIn R)) := by
  have hc : onWay4 1 E2 * onWay4 0 E1 = APFTarget.kron (APFTarget.kron E1 E2) (1 : M4) := by
    rw [onWay4_one, onWay4_zero, kron_mulG, kron_mulG, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hr : onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)) * onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1)) =
      APFTarget.kron (1 : M4) (APFTarget.kron (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1))
        (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2))) := by
    rw [onWay4_three, onWay4_two, kron_mulG, kron_mulG, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  calc _ = (readOut h * (onWay4 1 E2 * onWay4 0 E1)) *
        (onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)) * onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1))) *
        (meetK4 1 3 s2 * meetK4 0 2 s1) * resIn R := by
        simp only [Matrix.mul_assoc]
    _ = APFTarget.kron E1 E2 * (readOut h * APFTarget.kron (1 : M4) (APFTarget.kron
          (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1)) (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)))) *
          meetPairs s1 s2 * resIn R := by
        rw [hc, readOut_kron, hr, meet_pair, Matrix.mul_assoc (APFTarget.kron E1 E2)]
    _ = _ := by
        rw [readOut_kron1, readings_form]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rfl

variable {S : Type} {A : S → Type}

/-- Every leaf of the rest of a try, from the flat resource on the helpers, gives the carriers a multiple of CZ. -/
theorem success_leaf (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (s1 : Fin 4 → S) (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true)
    (l : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc))) (h : Fin 2 × Fin 2) :
    ∃ c : ℂ, readOut h * leafKM (succTree sem meets rd rdSide axis corr s1 hc) l *
      resIn (flatRes (fun _ => 1) (fun _ => 1)) = c • czM := by
  obtain ⟨k1, l4, e3⟩ := leaf_stepM _ _ _ l
  obtain ⟨k2, l5, e4⟩ := leaf_stepM _ _ _ l4
  obtain ⟨j1, l6, e5⟩ := leaf_stepM _ _ _ l5
  obtain ⟨j2, l7, e6⟩ := leaf_stepM _ _ _ l6
  change Fin 2 at k1 k2
  obtain ⟨cc, hcc⟩ := hcorr _ _ _ _ _ _ _ l7
  obtain ⟨κ1, y1, hK1⟩ := hrd (s1 2) j1
  obtain ⟨κ2, y2, hK2⟩ := hrd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2
  have hn1 : ∀ x, ‖corrC (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (s1 2) j1) (axis (s1 2)) (fun _ => 1) x‖ = 1 :=
    corrC_norm _ _ _ _ _ (hax _) (fun _ => by simp)
  have hn2 : ∀ y, ‖corrT (decide (k1 = 0)) (decide (k2 = 0))
      (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2)
      (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) (fun _ => 1) y‖ = 1 :=
    corrT_norm _ _ _ _ _ (hax _) (fun _ => by simp)
  have hasm := assembleR h (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (s1 2) j1)
    (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2) (axis (s1 2))
    (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) (flatRes (fun _ => 1) (fun _ => 1)) κ1 κ2 y1 y2
    (Matrix.diagonal fun x => star (corrC (decide (k1 = 0)) (decide (k2 = 0))
      (rdSide (s1 2) j1) (axis (s1 2)) (fun _ => 1) x))
    (Matrix.diagonal fun y => star (corrT (decide (k1 = 0)) (decide (k2 = 0))
      (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2)
      (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) (fun _ => 1) y))
  rw [cz_through_a_flat_resource, Matrix.mul_smul, undo_corr _ _ hn1 hn2, smul_smul] at hasm
  simp only [Matrix.mul_assoc] at hasm
  refine ⟨cc * (κ1 * κ2 * y1 h.1 * y2 h.2 * (1 / 4)), ?_⟩
  rw [show leafKM (succTree sem meets rd rdSide axis corr s1 hc) l = _ from e3]
  erw [e4, e5, e6]
  erw [hcc]
  have hKa : (jsem4 sem meets s1 (.inl ⟨2, rd (s1 2)⟩)).K j1 =
      onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis (rdSide (s1 2) j1) (axis (s1 2)))) :=
    congrArg (onWay4 2) hK1
  have hKb : (jsem4 sem meets (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1))
      (.inl ⟨3, rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)⟩)).K j2 =
      onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis (rdSide (Function.update s1 2
        ((sem (s1 2) (rd (s1 2))).next j1) 3) j2)
        (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)))) :=
    congrArg (onWay4 3) hK2
  have hMca : (jsem4 sem meets s1 (meetCA s1 hc.1)).K k1 = meetK4 0 2 (decide (k1 = 0)) := rfl
  have hMtb : (jsem4 sem meets s1 (meetTB s1 hc.2)).K k2 = meetK4 1 3 (decide (k2 = 0)) := rfl
  erw [hKa, hKb, hMca, hMtb]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hasm, smul_smul]

end Paths

section Parts

theorem czM_00 : czM (0, 0) (0, 0) = 1 := by simp [czM]

theorem czM_11 : czM (1, 1) (1, 1) = -1 := by simp [czM]

theorem parts_cz (c : ℂ) : czPart (c • czM) = c ∧ onePart (c • czM) = 0 := by
  simp only [czPart, onePart, Matrix.smul_apply, czM_00, czM_11, smul_eq_mul]
  constructor <;> ring

theorem parts_one (c : ℂ) : czPart (c • (1 : M4)) = 0 ∧ onePart (c • (1 : M4)) = c := by
  simp only [czPart, onePart, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  constructor <;> ring

theorem colWeight_resIn (u : Fin 2 × Fin 2 → ℂ) : colWeight (resIn u) = startWeight u := by
  unfold colWeight startWeight
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0, 0)]
  · simp [resIn]
  · intro y _ hy
    refine Finset.sum_eq_zero (fun ab _ => ?_)
    simp [resIn, hy]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- A multiple of CZ or of one: its parts along CZ and along one carry its weight, and its channel is theirs. -/
theorem part_form (c : ℂ) (b : Bool) :
    Complex.normSq (czPart (c • (if b then czM else 1))) + Complex.normSq (onePart (c • (if b then czM else 1))) =
        Complex.normSq c ∧
      ∀ ρ : M4, (c • (if b then czM else 1)) * ρ * (c • (if b then czM else 1))ᴴ =
        ((Complex.normSq (czPart (c • (if b then czM else 1))) : ℝ) : ℂ) • (czM * ρ * czMᴴ) +
          ((Complex.normSq (onePart (c • (if b then czM else 1))) : ℝ) : ℂ) • ρ := by
  have hn : star c * c = ((Complex.normSq c : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  cases b
  · simp only [Bool.false_eq_true, if_false, (parts_one c).1, (parts_one c).2, map_zero, zero_add, true_and]
    intro ρ
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hn]
    simp
  · simp only [if_true, (parts_cz c).1, (parts_cz c).2, map_zero, add_zero, true_and]
    intro ρ
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hn]
    simp

end Parts

section Frames

/-- A walked helper's frame: a flip of either helper or a diagonal on both keeps the resource flat, and diagonals on
the helpers alone bring any flat resource with unit phases back to the flat resource. -/
theorem star_mul_unit (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, hz]
  simp

theorem frame_fix (h1 h2 : Fin 2 → ℂ) (hn1 : ∀ x, ‖h1 x‖ = 1) (hn2 : ∀ y, ‖h2 y‖ = 1) :
    APFTarget.kron (Matrix.diagonal fun x => star (h1 x)) (Matrix.diagonal fun y => star (h2 y)) *ᵥ
      flatRes h1 h2 = flatRes (fun _ => 1) (fun _ => 1) := by
  funext ab
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ab]
  · simp only [APFTarget.kron, Matrix.diagonal_apply_eq, flatRes]
    have e1 := star_mul_unit _ (hn1 ab.1)
    have e2 := star_mul_unit _ (hn2 ab.2)
    linear_combination (1 / 2 * (if ab.1 = 1 ∧ ab.2 = 1 then (-1 : ℂ) else 1)) *
      (star (h2 ab.2) * h2 ab.2 * e1 + e2)
  · intro cd _ hcd
    simp only [APFTarget.kron]
    by_cases h1e : ab.1 = cd.1
    · have h2e : ab.2 ≠ cd.2 := fun h => hcd (Prod.ext h1e.symm h.symm)
      rw [Matrix.diagonal_apply_ne _ h2e]
      ring
    · rw [Matrix.diagonal_apply_ne _ h1e]
      ring
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem flip_b_flat (h1 h2 : Fin 2 → ℂ) :
    APFTarget.kron (1 : M2') !![0, 1; 1, 0] *ᵥ flatRes h1 h2 =
      flatRes (fun a => h1 a * (if a = 1 then -1 else 1)) (fun b => h2 (if b = 0 then 1 else 0)) := by
  funext ab
  obtain ⟨a, b⟩ := ab
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, APFTarget.kron, flatRes,
    Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp

theorem flip_a_flat (h1 h2 : Fin 2 → ℂ) :
    APFTarget.kron !![0, 1; 1, 0] (1 : M2') *ᵥ flatRes h1 h2 =
      flatRes (fun a => h1 (if a = 0 then 1 else 0)) (fun b => h2 b * (if b = 1 then -1 else 1)) := by
  funext ab
  obtain ⟨a, b⟩ := ab
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, APFTarget.kron, flatRes,
    Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp

theorem diag_flat (d1 d2 h1 h2 : Fin 2 → ℂ) :
    APFTarget.kron (Matrix.diagonal d1) (Matrix.diagonal d2) *ᵥ flatRes h1 h2 =
      flatRes (fun a => d1 a * h1 a) (fun b => d2 b * h2 b) := by
  funext ab
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ab]
  · simp only [APFTarget.kron, Matrix.diagonal_apply_eq, flatRes]
    ring
  · intro cd _ hcd
    simp only [APFTarget.kron]
    by_cases h1e : ab.1 = cd.1
    · have h2e : ab.2 ≠ cd.2 := fun h => hcd (Prod.ext h1e.symm h.symm)
      rw [Matrix.diagonal_apply_ne _ h2e]
      ring
    · rw [Matrix.diagonal_apply_ne _ h1e]
      ring
  · intro hx
    exact absurd (Finset.mem_univ _) hx

end Frames

section Retry

variable {S : Type} {A : S → Type}

/-- **Every leaf of the retry tree.** Let every leaf of `prep` act on the helpers alone and, where it ends with c
meeting a and b meeting t, take every start of the helpers to a multiple of the flat resource; with the reading
and the corrections as before. Then from every start of the helpers, on every leaf of up to N tries and every last
corner of the helpers, the carriers' map is a multiple of CZ or of one. -/
theorem retry_leaf_form (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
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
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x)))) :
    ∀ (N : ℕ) (s : Fin 4 → S) (v : Fin 2 × Fin 2 → ℂ)
      (l : Fin (leafNM (retryTree sem meets prep rd rdSide axis corr N s))) (h : Fin 2 × Fin 2),
      ∃ (c : ℂ) (b : Bool), readOut h * leafKM (retryTree sem meets prep rd rdSide axis corr N s) l * resIn v =
        c • (if b then czM else 1) := by
  intro N
  induction N with
  | zero =>
    intro s v l h
    refine ⟨v h, false, ?_⟩
    show readOut h * (1 : Matrix W4 W4 ℂ) * resIn v = _
    rw [Matrix.mul_one, readOut_resIn]
    simp
  | succ N ih =>
    intro s v l h
    obtain ⟨s1, l2, A0, ⟨l1, hA0, hend⟩, e1⟩ := leaf_graftM (prep s) _ l
    subst hend
    obtain ⟨Kh, hKh, hsucc⟩ := hprep s l1
    rcases leaf_diteM _ _ _ l2 with ⟨hc, l3, e2⟩ | ⟨hc, l3, e2⟩
    · obtain ⟨c0, hc0⟩ := hsucc hc v
      obtain ⟨c, hcz⟩ := success_leaf sem meets rd rdSide axis corr hrd hax hcorr _ hc l3 h
      refine ⟨c0 * c, true, ?_⟩
      rw [show leafKM (retryTree sem meets prep rd rdSide axis corr (N + 1) s) l = _ from e1, e2, ← hA0, hKh,
        ← Matrix.mul_assoc (readOut h), Matrix.mul_assoc _ (APFTarget.kron (1 : M4) Kh), kron1_resIn, hc0,
        resIn_smul, Matrix.mul_smul, hcz, smul_smul, if_pos rfl]
    · obtain ⟨c, b, hcb⟩ := ih (leafEndM (prep s) l1) (Kh *ᵥ v) l3 h
      refine ⟨c, b, ?_⟩
      rw [show leafKM (retryTree sem meets prep rd rdSide axis corr (N + 1) s) l = _ from e1, e2, ← hA0, hKh,
        ← Matrix.mul_assoc (readOut h), Matrix.mul_assoc _ (APFTarget.kron (1 : M4) Kh), kron1_resIn]
      exact hcb


/-- **The weight left along one, up to N tries.** With the hypotheses of `retry_leaf_form`, and where `prep`,
from every start of the helpers, ends without both meetings with weight at most `1 - q` times the start's: from
every start of the helpers, up to N tries leave along one at most `(1 - q) ^ N` times the start's weight. -/
theorem retry_oneWeight (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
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
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v) :
    ∀ (N : ℕ) (s : Fin 4 → S) (v : Fin 2 × Fin 2 → ℂ),
      oneWeight (retryTree sem meets prep rd rdSide axis corr N s) v ≤ (1 - q) ^ N * startWeight v := by
  intro N
  induction N with
  | zero =>
    intro s v
    show ∑ x : Fin 1 × (Fin 2 × Fin 2),
      Complex.normSq (onePart (readOut x.2 * (1 : Matrix W4 W4 ℂ) * resIn v)) ≤ (1 - q) ^ 0 * startWeight v
    simp only [Matrix.mul_one, readOut_resIn, (parts_one _).2, pow_zero, one_mul, Fintype.sum_prod_type,
      Finset.univ_unique, Finset.sum_singleton, startWeight, le_refl]
  | succ N ih =>
    intro s v
    unfold oneWeight
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq (sum_graftM (prep s) (fun s1 =>
      if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
        succTree sem meets rd rdSide axis corr s1 hc
      else retryTree sem meets prep rd rdSide axis corr N s1)
      (fun M => ∑ h, Complex.normSq (onePart (readOut h * M * resIn v))))) ?_
    have hleaf : ∀ l1 : Fin (leafNM (prep s)),
        (∑ l2 : Fin (leafNM ((fun s1 => if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
          succTree sem meets rd rdSide axis corr s1 hc
          else retryTree sem meets prep rd rdSide axis corr N s1) (leafEndM (prep s) l1))),
          ∑ h, Complex.normSq (onePart (readOut h * (leafKM ((fun s1 =>
            if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
              succTree sem meets rd rdSide axis corr s1 hc
            else retryTree sem meets prep rd rdSide axis corr N s1) (leafEndM (prep s) l1)) l2 *
              leafKM (prep s) l1) * resIn v))) ≤
        (1 - q) ^ N * (if meets (leafEndM (prep s) l1 0) (leafEndM (prep s) l1 2) = true ∧
          meets (leafEndM (prep s) l1 1) (leafEndM (prep s) l1 3) = true then 0
          else colWeight (leafKM (prep s) l1 * resIn v)) := by
      intro l1
      obtain ⟨Kh, hKh, hsucc⟩ := hprep s l1
      refine le_trans (le_of_eq (sum_leaves_dite
        (meets (leafEndM (prep s) l1 0) (leafEndM (prep s) l1 2) = true ∧
          meets (leafEndM (prep s) l1 1) (leafEndM (prep s) l1 3) = true)
        (fun hc => succTree sem meets rd rdSide axis corr (leafEndM (prep s) l1) hc)
        (fun _ => retryTree sem meets prep rd rdSide axis corr N (leafEndM (prep s) l1))
        (fun M => ∑ h, Complex.normSq (onePart (readOut h * (M * leafKM (prep s) l1) * resIn v))))) ?_
      by_cases hc : meets (leafEndM (prep s) l1 0) (leafEndM (prep s) l1 2) = true ∧
          meets (leafEndM (prep s) l1 1) (leafEndM (prep s) l1 3) = true
      · rw [dif_pos hc, if_pos hc, mul_zero]
        obtain ⟨c0, hc0⟩ := hsucc hc v
        refine le_of_eq (Finset.sum_eq_zero (fun l2 _ => Finset.sum_eq_zero (fun h _ => ?_)))
        obtain ⟨c, hcz⟩ := success_leaf sem meets rd rdSide axis corr hrd hax hcorr _ hc l2 h
        rw [hKh, ← Matrix.mul_assoc (readOut h), Matrix.mul_assoc _ (APFTarget.kron (1 : M4) Kh), kron1_resIn, hc0,
          resIn_smul, Matrix.mul_smul, hcz, smul_smul, (parts_cz _).2, map_zero]
      · rw [dif_neg hc, if_neg hc, hKh, kron1_resIn, colWeight_resIn]
        have e : ∀ (l2 : Fin (leafNM (retryTree sem meets prep rd rdSide axis corr N (leafEndM (prep s) l1))))
            (h : Fin 2 × Fin 2),
            readOut h * (leafKM (retryTree sem meets prep rd rdSide axis corr N (leafEndM (prep s) l1)) l2 *
              APFTarget.kron (1 : M4) Kh) * resIn v =
            readOut h * leafKM (retryTree sem meets prep rd rdSide axis corr N (leafEndM (prep s) l1)) l2 *
              resIn (Kh *ᵥ v) := by
          intro l2 h
          rw [← Matrix.mul_assoc (readOut h), Matrix.mul_assoc _ (APFTarget.kron (1 : M4) Kh), kron1_resIn]
        simp only [e]
        have hi := ih (leafEndM (prep s) l1) (Kh *ᵥ v)
        unfold oneWeight at hi
        rw [Fintype.sum_prod_type] at hi
        exact hi
    calc _ ≤ ∑ l1 : Fin (leafNM (prep s)), (1 - q) ^ N *
          (if meets (leafEndM (prep s) l1 0) (leafEndM (prep s) l1 2) = true ∧
            meets (leafEndM (prep s) l1 1) (leafEndM (prep s) l1 3) = true then 0
          else colWeight (leafKM (prep s) l1 * resIn v)) := Finset.sum_le_sum (fun l1 _ => hleaf l1)
      _ = (1 - q) ^ N * ∑ l1 : Fin (leafNM (prep s)),
          (if meets (leafEndM (prep s) l1 0) (leafEndM (prep s) l1 2) = true ∧
            meets (leafEndM (prep s) l1 1) (leafEndM (prep s) l1 3) = true then 0
          else colWeight (leafKM (prep s) l1 * resIn v)) := by rw [Finset.mul_sum]
      _ ≤ (1 - q) ^ N * ((1 - q) * startWeight v) :=
          mul_le_mul_of_nonneg_left (hq s v) (pow_nonneg (sub_nonneg.2 hq1) N)
      _ = (1 - q) ^ (N + 1) * startWeight v := by ring


theorem colWeight_eq (M : Matrix W4 (Fin 2 × Fin 2) ℂ) : ((colWeight M : ℝ) : ℂ) = (Mᴴ * M) (0, 0) (0, 0) := by
  simp only [colWeight, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

/-- From any start of the helpers, the weights of a tree's leaves sum to the start's. -/
theorem colWeights_sum (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (v : Fin 2 × Fin 2 → ℂ) :
    ∑ l, colWeight (leafKM t l * resIn v) = startWeight v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← colWeight_resIn, colWeight_eq]
  simp only [colWeight_eq]
  rw [← Matrix.sum_apply]
  have e : ∑ l, (leafKM t l * resIn v)ᴴ * (leafKM t l * resIn v) =
      (resIn v)ᴴ * (∑ l, (leafKM t l)ᴴ * leafKM t l) * resIn v := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, leaves_sum_oneM (jsem4_complete sem meets) t, Matrix.mul_one]

/-- The failure bound asked of `prep` follows from a success bound: where from every start of the helpers `prep`
ends with both meetings with weight at least `q` times the start's, it ends without them with weight at most
`1 - q` times the start's. -/
theorem fail_bound_of_success_bound (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (q : ℝ)
    (hs : ∀ s (v : Fin 2 × Fin 2 → ℂ), q * startWeight v ≤ ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then colWeight (leafKM (prep s) l * resIn v)
        else 0))
    (s : Fin 4 → S) (v : Fin 2 × Fin 2 → ℂ) :
    ∑ l : Fin (leafNM (prep s)),
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) ≤ (1 - q) * startWeight v := by
  have htot := colWeights_sum sem meets (prep s) v
  have hsplit : ∀ l : Fin (leafNM (prep s)), colWeight (leafKM (prep s) l * resIn v) =
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then colWeight (leafKM (prep s) l * resIn v)
        else 0) +
      (if meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
          meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true then 0
        else colWeight (leafKM (prep s) l * resIn v)) := by
    intro l
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun l _ => hsplit l), Finset.sum_add_distrib] at htot
  have := hs s v
  linarith

/-- **Up to N tries, on the carriers.** With the hypotheses of `retry_oneWeight`, from the helpers at both sides:
there is a weight p, at least `1 - (1 - q) ^ N` and at most one, with which up to N tries act on the two carriers as
CZ, and with the rest of the weight as nothing at all. -/
theorem retries_act_on_the_carriers_as_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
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
    ∃ p : ℝ, 1 - (1 - q) ^ N ≤ p ∧ p ≤ 1 ∧ ∀ ρ : M4,
      ∑ x : Fin (leafNM (retryTree sem meets prep rd rdSide axis corr N s0)) × (Fin 2 × Fin 2),
        (readOut x.2 * leafKM (retryTree sem meets prep rd rdSide axis corr N s0) x.1 * helpersIn) * ρ *
          (readOut x.2 * leafKM (retryTree sem meets prep rd rdSide axis corr N s0) x.1 * helpersIn)ᴴ =
        (p : ℂ) • (czM * ρ * czMᴴ) + ((1 - p : ℝ) : ℂ) • ρ := by
  have hform : ∀ x : Fin (leafNM (retryTree sem meets prep rd rdSide axis corr N s0)) × (Fin 2 × Fin 2),
      ∃ (c : ℂ) (b : Bool), readOut x.2 * leafKM (retryTree sem meets prep rd rdSide axis corr N s0) x.1 * helpersIn =
        c • (if b then czM else 1) :=
    fun x => retry_leaf_form sem meets prep rd rdSide axis corr hprep hrd hax hcorr N s0 (fun _ => 1 / 2) x.1 x.2
  choose c b hcb using hform
  have hsum := carriers_sum_one sem meets (retryTree sem meets prep rd rdSide axis corr N s0)
  have hK : ∀ x : Fin (leafNM (retryTree sem meets prep rd rdSide axis corr N s0)) × (Fin 2 × Fin 2),
      (c x • (if b x then czM else 1))ᴴ * (c x • (if b x then czM else 1)) =
        ((Complex.normSq (c x) : ℝ) : ℂ) • (1 : M4) := by
    intro x
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
    congr 1
    split_ifs
    · exact czM_unitary
    · simp
  simp only [hcb, hK] at hsum
  rw [← Finset.sum_smul] at hsum
  have htot : (∑ x, Complex.normSq (c x) : ℝ) = 1 := by
    have h00 := congrFun (congrFun hsum (0, 0)) (0, 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact_mod_cast h00
  have hone : (∑ x, Complex.normSq (onePart (c x • (if b x then czM else 1))) : ℝ) ≤ (1 - q) ^ N := by
    have hw := retry_oneWeight sem meets prep rd rdSide axis corr hprep hrd hax hcorr q hq1 hq N s0 (fun _ => 1 / 2)
    have hs : startWeight (fun _ : Fin 2 × Fin 2 => (1 / 2 : ℂ)) = 1 := by
      simp only [startWeight, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofNat]
      norm_num
    rw [hs, mul_one] at hw
    unfold oneWeight at hw
    simp only [show resIn (fun _ : Fin 2 × Fin 2 => (1 / 2 : ℂ)) = helpersIn from rfl, hcb] at hw
    exact hw
  have hsplit : ∀ x : Fin (leafNM (retryTree sem meets prep rd rdSide axis corr N s0)) × (Fin 2 × Fin 2),
      Complex.normSq (czPart (c x • (if b x then czM else 1))) =
        Complex.normSq (c x) - Complex.normSq (onePart (c x • (if b x then czM else 1))) := by
    intro x
    rw [← (part_form (c x) (b x)).1]
    ring
  refine ⟨∑ x, Complex.normSq (czPart (c x • (if b x then czM else 1))), ?_, ?_, fun ρ => ?_⟩
  · rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_sub_distrib, htot]
    linarith
  · rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_sub_distrib, htot]
    have : (0 : ℝ) ≤ ∑ x, Complex.normSq (onePart (c x • (if b x then czM else 1))) :=
      Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)
    linarith
  · have h1p : (1 - ∑ x, Complex.normSq (czPart (c x • (if b x then czM else 1))) : ℝ) =
        ∑ x, Complex.normSq (onePart (c x • (if b x then czM else 1))) := by
      rw [← htot, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hsplit x]
      ring
    rw [h1p]
    simp only [hcb]
    rw [Finset.sum_congr rfl (fun x _ => (part_form (c x) (b x)).2 ρ), Finset.sum_add_distrib, ← Finset.sum_smul,
      ← Finset.sum_smul]
    push_cast
    rfl

/-- **As near as one likes.** With the hypotheses of `retry_oneWeight` and `q` above nought: for every ε above
nought, some number of tries acts on the two carriers as CZ with a weight at least `1 - ε`, and with the rest of the
weight as nothing at all. -/
theorem retries_come_as_near_to_CZ_on_the_carriers_as_one_likes
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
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
    (s0 : Fin 4 → S) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (p : ℝ), 1 - ε ≤ p ∧ p ≤ 1 ∧ ∀ ρ : M4,
      ∑ x : Fin (leafNM (retryTree sem meets prep rd rdSide axis corr N s0)) × (Fin 2 × Fin 2),
        (readOut x.2 * leafKM (retryTree sem meets prep rd rdSide axis corr N s0) x.1 * helpersIn) * ρ *
          (readOut x.2 * leafKM (retryTree sem meets prep rd rdSide axis corr N s0) x.1 * helpersIn)ᴴ =
        (p : ℂ) • (czM * ρ * czMᴴ) + ((1 - p : ℝ) : ℂ) • ρ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show 1 - q < 1 by linarith)
  obtain ⟨p, hp1, hp2, hch⟩ :=
    retries_act_on_the_carriers_as_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q
      sem meets prep rd rdSide axis corr hprep hrd hax hcorr q hq1 hq N s0
  exact ⟨N, p, by linarith, hp2, hch⟩

/-- One try with nothing after it is the resource tree. -/
theorem one_try_is_the_resource_tree (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (s0 : Fin 4 → S) :
    retryTree sem meets prep rd rdSide axis corr 1 s0 = resTree sem meets prep rd rdSide axis corr s0 := rfl

end Retry

/-- The one world's meeting rule asks one context and one place. -/
theorem oneWorldMeets_iff (s s' : APFSib.WorldInst.Sit) :
    oneWorldMeets s s' = true ↔ s.2.1 = s'.2.1 ∧ s.2.2 = s'.2.2 := by
  simp [oneWorldMeets]

end APFSib.ResRetryThm
