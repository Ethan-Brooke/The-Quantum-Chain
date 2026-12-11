/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_with_its_slots_exact_the_CZ_resource_tree_acts_on_the_two_carriers_as_CZ_with_a_weight_p_and_otherwise_leaves_them_as_they_were
title: With its slots exact, the CZ resource tree acts on the two carriers as CZ with a weight p and otherwise leaves
 them as they were
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 09:53 and 09:58 Pacific, to this seat's MSG_286. This seat's CZ resource (NOTE
 of 10:07) and the world of two carriers and two helpers (the Defs filed with this file). The builder's pass 308: a
 meeting only where two numbers meet.
status: THEOREMS, on any one world and any rule of meeting, of the slots' exact matrices as hypotheses.
statement:
 1. onWay4_zero to onWay4_three, kron lemmas, kron1_resIn, resIn_smul, meet_pair, readOut_kron, readOut_kron1,
    readOut_resIn, readings_form, assemble, diag_star_mul, undo_corr: one path of the tree, piece by piece.
 2. leaf_stepM, leaf_graftM, leaf_diteM, leaves_sum_oneM: leaves of steps, grafts (with ends) and conditions, and
    completeness.
 3. onWay4_complete, meetK4_complete, jsem4_complete, readOut_sum, helpersIn_iso, czM_unitary, carriers_sum_one:
    every act is complete, and every tree's carriers' maps sum to one, the helpers at both sides and forgotten.
 4. every_leaf_of_the_resource_tree: where every leaf of prep acts on the helpers alone and, where it ends with a
    meeting c and b meeting t, leaves the helpers' start at a multiple of the flat resource; where the reading is a
    multiple of a vector times the row of its side on its axis, of size one; and where every leaf of the corrections
    is a multiple of the conjugates of the outcome's diagonals: every carriers' map is a multiple of CZ or of one.
 5. the_resource_tree_acts_on_the_carriers_as_CZ_with_a_weight_p_and_otherwise_leaves_them_as_they_were: there is
    p in [0, 1] with the carriers' channel p · CZ ρ CZᴴ + (1 − p) · ρ, for every ρ.
note: The hypotheses are the slots' exact matrices and the reading's form. In the one world prep and the corrections
 are approached, not exact; how large p is, is how often prep brings the helpers to the carriers. That is the
 builder's (reachability, U2). That the world's x-reading has the form asked, a multiple of a vector times its row,
 is read from `xread_reading_shape` and not typed here. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheWorldOfTwoCarriersAndTwoHelpersWithMeetingsOfferedOnlyWhereTwoNumbersMeetAndTheCZResourceTree
import Theorems.Thm_APFSib_through_a_flat_resource_on_two_helpers_each_carrier_meeting_its_helper_and_the_helpers_read_on_their_axes_give_CZ_on_every_outcome_and_two_fresh_helpers_make_the_resource

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld

namespace APFSib.ResWorldThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem onWay4_zero (K : M2') : onWay4 0 K = APFTarget.kron (APFTarget.kron K (1 : M2')) (1 : M4) := by
  ext ⟨⟨c, t⟩, ⟨a, b⟩⟩ ⟨⟨c', t'⟩, ⟨a', b'⟩⟩
  simp only [onWay4, side4, APFTarget.kron, Matrix.of_apply, Matrix.one_apply, Fin.forall_fin_succ, Prod.mk.injEq]
  simp only [Fin.isValue, Matrix.cons_val_zero, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and]
  split_ifs <;> simp_all

theorem onWay4_one (K : M2') : onWay4 1 K = APFTarget.kron (APFTarget.kron (1 : M2') K) (1 : M4) := by
  ext ⟨⟨c, t⟩, ⟨a, b⟩⟩ ⟨⟨c', t'⟩, ⟨a', b'⟩⟩
  simp only [onWay4, side4, APFTarget.kron, Matrix.of_apply, Matrix.one_apply, Fin.forall_fin_succ, Prod.mk.injEq]
  simp only [Fin.isValue, Matrix.cons_val_zero, ne_eq, IsEmpty.forall_iff]
  split_ifs <;> simp_all

theorem onWay4_two (K : M2') : onWay4 2 K = APFTarget.kron (1 : M4) (APFTarget.kron K (1 : M2')) := by
  ext ⟨⟨c, t⟩, ⟨a, b⟩⟩ ⟨⟨c', t'⟩, ⟨a', b'⟩⟩
  simp only [onWay4, side4, APFTarget.kron, Matrix.of_apply, Matrix.one_apply, Fin.forall_fin_succ, Prod.mk.injEq]
  simp only [Fin.isValue, Matrix.cons_val_zero, ne_eq, IsEmpty.forall_iff]
  split_ifs <;> simp_all

theorem onWay4_three (K : M2') : onWay4 3 K = APFTarget.kron (1 : M4) (APFTarget.kron (1 : M2') K) := by
  ext ⟨⟨c, t⟩, ⟨a, b⟩⟩ ⟨⟨c', t'⟩, ⟨a', b'⟩⟩
  simp only [onWay4, side4, APFTarget.kron, Matrix.of_apply, Matrix.one_apply, Fin.forall_fin_succ, Prod.mk.injEq]
  simp only [Fin.isValue, Matrix.cons_val_zero, ne_eq, IsEmpty.forall_iff]
  split_ifs <;> simp_all

theorem kron_mulG {a b c d e f : Type} [Fintype b] [Fintype d] (A : Matrix a b ℂ) (B : Matrix c d ℂ)
    (C : Matrix b e ℂ) (D : Matrix d f ℂ) :
    APFTarget.kron A B * APFTarget.kron C D = APFTarget.kron (A * C) (B * D) := by
  ext p q
  simp only [Matrix.mul_apply, APFTarget.kron, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

theorem kron_one_one4 : APFTarget.kron (1 : M2') (1 : M2') = (1 : M4) := by
  ext p q
  simp only [APFTarget.kron, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem kron1_resIn (Kh : M4) (R : Fin 2 × Fin 2 → ℂ) :
    APFTarget.kron (1 : M4) Kh * resIn R = resIn (Kh *ᵥ R) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · simp only [APFTarget.kron, resIn, Matrix.of_apply, Matrix.one_apply_eq, one_mul, Matrix.mulVec, dotProduct]
    split_ifs <;> simp
  · intro w1 _ hw
    simp only [APFTarget.kron, Matrix.one_apply_ne (Ne.symm hw), zero_mul, Finset.sum_const_zero]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem resIn_smul (c : ℂ) (R : Fin 2 × Fin 2 → ℂ) : resIn (c • R) = c • resIn R := by
  ext x y
  simp only [resIn, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem meet_pair (s1 s2 : Bool) : meetK4 1 3 s2 * meetK4 0 2 s1 = meetPairs s1 s2 := by
  simp only [meetK4, meetPairs, Matrix.diagonal_mul_diagonal]
  congr 1
  funext w
  simp only [side4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem readOut_kron (M : M4) (h : Fin 2 × Fin 2) :
    readOut h * APFTarget.kron M (1 : M4) = M * readOut h := by
  ext y w
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (y, h), Finset.sum_eq_single w.1]
  · simp only [readOut, APFTarget.kron, Matrix.of_apply, Matrix.one_apply, and_self, if_true, one_mul, true_and]
    by_cases hw : w.2 = h
    · simp [hw]
    · simp [hw, Ne.symm hw]
  · intro y' _ hy'
    simp [readOut, Ne.symm hy']
  · intro hx
    exact absurd (Finset.mem_univ _) hx
  · intro z _ hz
    simp only [readOut, Matrix.of_apply]
    rw [if_neg (fun hc => hz (Prod.ext hc.1 hc.2)), zero_mul]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem readOut_kron1 (Kh : M4) (h : Fin 2 × Fin 2) :
    readOut h * APFTarget.kron (1 : M4) Kh = Matrix.of fun y w => if w.1 = y then Kh h w.2 else 0 := by
  ext y w
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, h)]
  · simp only [readOut, APFTarget.kron, Matrix.of_apply, Matrix.one_apply, and_self, if_true, one_mul]
    by_cases hw : w.1 = y
    · simp [hw]
    · simp [hw, Ne.symm hw]
  · intro z _ hz
    simp only [readOut, Matrix.of_apply]
    rw [if_neg (fun hc => hz (Prod.ext hc.1 hc.2)), zero_mul]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem readOut_resIn (R : Fin 2 × Fin 2 → ℂ) (h : Fin 2 × Fin 2) :
    readOut h * resIn R = R h • (1 : M4) := by
  ext y y'
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, h)]
  · simp only [readOut, resIn, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, and_self, if_true, one_mul,
      smul_eq_mul]
    by_cases hy : y = y'
    · simp [hy]
    · simp [hy]
  · intro z _ hz
    simp only [readOut, Matrix.of_apply]
    rw [if_neg (fun hc => hz (Prod.ext hc.1 hc.2)), zero_mul]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

section Leaves

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J}

theorem leaf_stepM (s : J) (b : B s) (child : (j : Fin (isem s b).n) → TreeM B isem ((isem s b).next j))
    (l : Fin (leafNM (TreeM.step s b child))) :
    ∃ (j : Fin (isem s b).n) (l' : Fin (leafNM (child j))),
      leafKM (TreeM.step s b child) l = leafKM (child j) l' * (isem s b).K j :=
  ⟨_, _, rfl⟩

theorem leaf_graftM {s : J} (t : TreeM B isem s) (k : ∀ s', TreeM B isem s') (l : Fin (leafNM (graftM t k))) :
    ∃ (s' : J) (l2 : Fin (leafNM (k s'))) (A0 : Matrix ι ι ℂ), (∃ l1, leafKM t l1 = A0 ∧ leafEndM t l1 = s') ∧
      leafKM (graftM t k) l = leafKM (k s') l2 * A0 := by
  induction t with
  | done s => exact ⟨s, l, 1, ⟨⟨0, Nat.one_pos⟩, rfl, rfl⟩, (Matrix.mul_one _).symm⟩
  | step s b child ih =>
    obtain ⟨j, l', hl⟩ := leaf_stepM s b (fun j => graftM (child j) k) l
    obtain ⟨s', l2, A0, ⟨l1, hl1, he1⟩, h⟩ := ih j l'
    refine ⟨s', l2, A0 * (isem s b).K j,
      ⟨finSigmaFinEquiv (n := fun j => leafNM (child j)) ⟨j, l1⟩, ?_, ?_⟩, ?_⟩
    · show leafKM (child ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm
          (finSigmaFinEquiv ⟨j, l1⟩)).1) _ * _ = _
      rw [Equiv.symm_apply_apply]
      exact congrArg (· * (isem s b).K j) hl1
    · show leafEndM (child ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm
          (finSigmaFinEquiv ⟨j, l1⟩)).1) _ = _
      rw [Equiv.symm_apply_apply]
      exact he1
    · rw [← Matrix.mul_assoc, ← h]
      exact hl

theorem leaf_diteM (p : Prop) [Decidable p] {s : J} (t : p → TreeM B isem s) (u : ¬p → TreeM B isem s)
    (l : Fin (leafNM (if hp : p then t hp else u hp))) :
    (∃ hp : p, ∃ l', leafKM (if hp : p then t hp else u hp) l = leafKM (t hp) l') ∨
      (∃ hp : ¬p, ∃ l', leafKM (if hp : p then t hp else u hp) l = leafKM (u hp) l') := by
  by_cases hp : p
  · left
    refine ⟨hp, ?_⟩
    revert l
    rw [dif_pos hp]
    exact fun l => ⟨l, rfl⟩
  · right
    refine ⟨hp, ?_⟩
    revert l
    rw [dif_neg hp]
    exact fun l => ⟨l, rfl⟩

end Leaves

/-- The readings of the two helpers, each a multiple of a vector times a row, read at the helpers' last corners. -/
theorem readings_form (h : Fin 2 × Fin 2) (κ1 κ2 : ℂ) (y1 y2 r1 r2 : Fin 2 → ℂ) :
    (Matrix.of fun (y : Fin 2 × Fin 2) (w : W4) => if w.1 = y then
        APFTarget.kron (κ1 • Matrix.vecMulVec y1 r1) (κ2 • Matrix.vecMulVec y2 r2) h w.2 else 0) =
      (κ1 * κ2 * y1 h.1 * y2 h.2) • (Matrix.of fun (y : Fin 2 × Fin 2) (w : W4) =>
        if w.1 = y then r1 w.2.1 * r2 w.2.2 else 0) := by
  ext y w
  simp only [Matrix.of_apply, Matrix.smul_apply, APFTarget.kron, Matrix.vecMulVec_apply, smul_eq_mul]
  split_ifs <;> ring

/-- One path of the resource tree, each piece its matrix, after the helpers' start and read at their last corners. -/
theorem assemble (h : Fin 2 × Fin 2) (s1 s2 m1 m2 : Bool) (v1 v2 : ℂ) (Kh : M4) (κ1 κ2 : ℂ)
    (y1 y2 : Fin 2 → ℂ) (E1 E2 : M2') :
    readOut h * (onWay4 1 E2 * onWay4 0 E1) *
        onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)) * onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1)) *
        meetK4 1 3 s2 * meetK4 0 2 s1 * APFTarget.kron (1 : M4) Kh * helpersIn =
      (κ1 * κ2 * y1 h.1 * y2 h.2) • (APFTarget.kron E1 E2 *
        (readHelpers m1 v1 m2 v2 * meetPairs s1 s2 * resIn (Kh *ᵥ fun _ => (1 / 2 : ℂ)))) := by
  have hc : onWay4 1 E2 * onWay4 0 E1 = APFTarget.kron (APFTarget.kron E1 E2) (1 : M4) := by
    rw [onWay4_one, onWay4_zero, kron_mulG, kron_mulG, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hr : onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)) * onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1)) =
      APFTarget.kron (1 : M4) (APFTarget.kron (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1))
        (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2))) := by
    rw [onWay4_three, onWay4_two, kron_mulG, kron_mulG, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  calc _ = (readOut h * (onWay4 1 E2 * onWay4 0 E1)) *
        (onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)) * onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1))) *
        (meetK4 1 3 s2 * meetK4 0 2 s1) * (APFTarget.kron (1 : M4) Kh * helpersIn) := by
        simp only [Matrix.mul_assoc]
    _ = APFTarget.kron E1 E2 * (readOut h * APFTarget.kron (1 : M4) (APFTarget.kron
          (κ1 • Matrix.vecMulVec y1 (rowAxis m1 v1)) (κ2 • Matrix.vecMulVec y2 (rowAxis m2 v2)))) *
          meetPairs s1 s2 * resIn (Kh *ᵥ fun _ => (1 / 2 : ℂ)) := by
        rw [hc, readOut_kron, hr, meet_pair, helpersIn, kron1_resIn, Matrix.mul_assoc (APFTarget.kron E1 E2)]
    _ = _ := by
        rw [readOut_kron1, readings_form]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rfl

theorem diag_star_mul (g : Fin 2 → ℂ) (hg : ∀ x, ‖g x‖ = 1) :
    Matrix.diagonal (fun x => star (g x)) * Matrix.diagonal g = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [RCLike.star_def, RCLike.conj_mul, hg x]
  simp

theorem undo_corr (g1 g2 : Fin 2 → ℂ) (h1 : ∀ x, ‖g1 x‖ = 1) (h2 : ∀ y, ‖g2 y‖ = 1) :
    APFTarget.kron (Matrix.diagonal fun x => star (g1 x)) (Matrix.diagonal fun y => star (g2 y)) *
      (APFTarget.kron (Matrix.diagonal g1) (Matrix.diagonal g2) * czM) = czM := by
  rw [← Matrix.mul_assoc, kron_mulG, diag_star_mul _ h1, diag_star_mul _ h2, kron_one_one4, Matrix.one_mul]

theorem kron_ctG {a b c d : Type} (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    (APFTarget.kron A B)ᴴ = APFTarget.kron Aᴴ Bᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, APFTarget.kron, star_mul']

theorem kron_sum_leftG {a b c d ι : Type} (u : Finset ι) (B : Matrix c d ℂ) (F : ι → Matrix a b ℂ) :
    APFTarget.kron (∑ i ∈ u, F i) B = ∑ i ∈ u, APFTarget.kron (F i) B := by
  ext p q
  simp only [APFTarget.kron, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum_rightG {a b c d ι : Type} (u : Finset ι) (A : Matrix a b ℂ) (F : ι → Matrix c d ℂ) :
    APFTarget.kron A (∑ i ∈ u, F i) = ∑ i ∈ u, APFTarget.kron A (F i) := by
  ext p q
  simp only [APFTarget.kron, Matrix.sum_apply, Finset.mul_sum]

theorem kron_one_oneG {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] :
    APFTarget.kron (1 : Matrix a a ℂ) (1 : Matrix b b ℂ) = 1 := by
  ext p q
  simp only [APFTarget.kron, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- A complete family on one number stays complete on the four. -/
theorem onWay4_complete (i : Fin 4) {n : ℕ} (K : Fin n → M2') (h : ∑ j, (K j)ᴴ * K j = 1) :
    ∑ j, (onWay4 i (K j))ᴴ * onWay4 i (K j) = 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, onWay4_zero, kron_ctG, kron_mulG, Matrix.one_mul, Matrix.conjTranspose_one]
    rw [← kron_sum_leftG, ← kron_sum_leftG, h, kron_one_oneG, kron_one_oneG]
  · simp only [Fin.mk_one, onWay4_one, kron_ctG, kron_mulG, Matrix.one_mul, Matrix.conjTranspose_one]
    rw [← kron_sum_leftG, ← kron_sum_rightG, h, kron_one_oneG, kron_one_oneG]
  · simp only [Fin.reduceFinMk, onWay4_two, kron_ctG, kron_mulG, Matrix.one_mul, Matrix.conjTranspose_one]
    rw [← kron_sum_rightG, ← kron_sum_leftG, h, kron_one_oneG, kron_one_oneG]
  · simp only [Fin.reduceFinMk, onWay4_three, kron_ctG, kron_mulG, Matrix.one_mul, Matrix.conjTranspose_one]
    rw [← kron_sum_rightG, ← kron_sum_rightG, h, kron_one_oneG, kron_one_oneG]

theorem meetK4_complete (i j : Fin 4) :
    ∑ k : Fin 2, (meetK4 i j (decide (k = 0)))ᴴ * meetK4 i j (decide (k = 0)) = 1 := by
  rw [Fin.sum_univ_two]
  ext x y
  simp only [meetK4, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hs : side4 i x = side4 j x <;> simp [hs]
  · simp [hxy]

section LeavesSum

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → InstM W4 J}

/-- Where every instrument is complete, the maps along a tree's leaves sum to one. -/
theorem leaves_sum_oneM (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J}
    (t : TreeM B isem s) : ∑ l, (leafKM t l)ᴴ * leafKM t l = 1 := by
  induction t with
  | done s =>
    show ∑ l : Fin 1, (1 : Matrix W4 W4 ℂ)ᴴ * 1 = 1
    simp
  | step s b child ih =>
    have : ∑ l, (leafKM (TreeM.step s b child) l)ᴴ * leafKM (TreeM.step s b child) l =
        ∑ j, ((isem s b).K j)ᴴ * (∑ l, (leafKM (child j) l)ᴴ * leafKM (child j) l) * (isem s b).K j := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      rw [show (∑ j, ∑ l, ((isem s b).K j)ᴴ * ((leafKM (child j) l)ᴴ * leafKM (child j) l) * (isem s b).K j) =
          ∑ p : (j : Fin (isem s b).n) × Fin (leafNM (child j)),
            ((isem s b).K p.1)ᴴ * ((leafKM (child p.1) p.2)ᴴ * leafKM (child p.1) p.2) * (isem s b).K p.1
          from (Fintype.sum_sigma (fun p : (j : Fin (isem s b).n) × Fin (leafNM (child j)) =>
            ((isem s b).K p.1)ᴴ * ((leafKM (child p.1) p.2)ᴴ * leafKM (child p.1) p.2) * (isem s b).K p.1)).symm]
      show ∑ l : Fin (∑ j, leafNM (child j)), _ = _
      refine (Fintype.sum_equiv (finSigmaFinEquiv (n := fun j => leafNM (child j))) _ _ (fun x => ?_)).symm
      simp only [leafKM, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [Equiv.symm_apply_apply]
    rw [this]
    simp only [ih, Matrix.mul_one]
    exact hc s b

end LeavesSum

theorem readOut_sum : ∑ h, (readOut h)ᴴ * readOut h = (1 : Matrix W4 W4 ℂ) := by
  ext w w'
  rw [Matrix.sum_apply, Finset.sum_eq_single w.2]
  · rw [Matrix.mul_apply, Finset.sum_eq_single w.1]
    · simp only [Matrix.conjTranspose_apply, readOut, Matrix.of_apply, and_self, if_true, star_one, one_mul,
        Matrix.one_apply]
      by_cases hw : w = w'
      · subst hw
        simp
      · have : ¬ (w'.1 = w.1 ∧ w'.2 = w.2) := fun hc => hw (Prod.ext hc.1.symm hc.2.symm)
        simp [hw, this]
    · intro y _ hy
      simp [readOut, Ne.symm hy]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · intro h _ hh
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp [readOut, Ne.symm hh]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem helpersIn_iso : helpersInᴴ * helpersIn = (1 : M4) := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp only [Matrix.conjTranspose_apply, helpersIn, resIn, Matrix.of_apply, if_true, Matrix.one_apply]
    by_cases hy : y = y'
    · subst hy
      simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    · simp [hy]
  · intro y0 _ hy0
    simp [helpersIn, resIn, hy0]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem czM_unitary : czMᴴ * czM = (1 : M4) := by
  rw [czM, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  by_cases hy : y.1 = 1 ∧ y.2 = 1
  · simp only [Pi.star_apply, if_pos hy]
    simp
  · simp only [Pi.star_apply, if_neg hy]
    simp

section Tree

variable {S : Type} {A : S → Type}

/-- Every act of the world of two carriers and two helpers is complete. -/
theorem jsem4_complete (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S) (a : JAct4 A meets s) :
    ∑ j, ((jsem4 sem meets s a).K j)ᴴ * (jsem4 sem meets s a).K j = 1 := by
  rcases a with ⟨i, a⟩ | ⟨⟨i, j⟩, hij⟩
  · exact onWay4_complete i (sem (s i) a).K (sem (s i) a).sum_one
  · exact meetK4_complete i j

/-- **Every leaf of the CZ resource tree.** Let every leaf of `prep` act on the helpers alone, and where it ends with
a meeting c and b meeting t, leave the helpers' start at a multiple of the flat resource; let the reading leave a
multiple of a vector times the row of its side on its axis, of size one; and let every leaf of the corrections be a
multiple of the conjugate of the diagonals the outcome leaves. Then on every leaf and every last corner of the
helpers, the carriers' map is a multiple of CZ (where the helpers met the carriers) or a multiple of the unit (where
they did not). -/
theorem every_leaf_of_the_resource_tree (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∃ c : ℂ, (Kh *ᵥ fun _ => (1 / 2 : ℂ)) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (s0 : Fin 4 → S) (l : Fin (leafNM (resTree sem meets prep rd rdSide axis corr s0))) (h : Fin 2 × Fin 2) :
    (∃ c : ℂ, readOut h * leafKM (resTree sem meets prep rd rdSide axis corr s0) l * helpersIn = c • czM) ∨
      (∃ c : ℂ, readOut h * leafKM (resTree sem meets prep rd rdSide axis corr s0) l * helpersIn = c • (1 : M4)) := by
  obtain ⟨s1, l2, A0, ⟨l1, hA0, hend⟩, e1⟩ := leaf_graftM (prep s0) _ l
  subst hend
  obtain ⟨Kh, hKh, hsucc⟩ := hprep s0 l1
  rcases leaf_diteM _ _ _ l2 with ⟨hc, l3, e2⟩ | ⟨hc, l3, e2⟩
  · left
    obtain ⟨c0, hc0⟩ := hsucc hc
    obtain ⟨k1, l4, e3⟩ := leaf_stepM _ _ _ l3
    obtain ⟨k2, l5, e4⟩ := leaf_stepM _ _ _ l4
    obtain ⟨j1, l6, e5⟩ := leaf_stepM _ _ _ l5
    obtain ⟨j2, l7, e6⟩ := leaf_stepM _ _ _ l6
    change Fin 2 at k1 k2
    obtain ⟨cc, hcc⟩ := hcorr _ _ _ _ _ _ _ l7
    obtain ⟨κ1, y1, hK1⟩ := hrd (leafEndM (prep s0) l1 2) j1
    obtain ⟨κ2, y2, hK2⟩ := hrd (Function.update (leafEndM (prep s0) l1) 2
      ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3) j2
    have hn1 : ∀ x, ‖corrC (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (leafEndM (prep s0) l1 2) j1)
        (axis (leafEndM (prep s0) l1 2)) (fun _ => 1) x‖ = 1 :=
      corrC_norm _ _ _ _ _ (hax _) (fun _ => by simp)
    have hn2 : ∀ y, ‖corrT (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (Function.update (leafEndM (prep s0) l1) 2
        ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3) j2)
        (axis (Function.update (leafEndM (prep s0) l1) 2
        ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3)) (fun _ => 1) y‖ = 1 :=
      corrT_norm _ _ _ _ _ (hax _) (fun _ => by simp)
    have hasm := assemble h (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (leafEndM (prep s0) l1 2) j1)
      (rdSide (Function.update (leafEndM (prep s0) l1) 2
        ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3) j2)
      (axis (leafEndM (prep s0) l1 2))
      (axis (Function.update (leafEndM (prep s0) l1) 2
        ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3)) Kh κ1 κ2 y1 y2
      (Matrix.diagonal fun x => star (corrC (decide (k1 = 0)) (decide (k2 = 0))
        (rdSide (leafEndM (prep s0) l1 2) j1) (axis (leafEndM (prep s0) l1 2)) (fun _ => 1) x))
      (Matrix.diagonal fun y => star (corrT (decide (k1 = 0)) (decide (k2 = 0))
        (rdSide (Function.update (leafEndM (prep s0) l1) 2
          ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3) j2)
        (axis (Function.update (leafEndM (prep s0) l1) 2
          ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3)) (fun _ => 1) y))
    rw [hc0, resIn_smul, Matrix.mul_smul, Matrix.mul_smul, cz_through_a_flat_resource, Matrix.mul_smul,
      undo_corr _ _ hn1 hn2, smul_smul, smul_smul] at hasm
    simp only [Matrix.mul_assoc] at hasm
    refine ⟨cc * (κ1 * κ2 * y1 h.1 * y2 h.2 * (c0 * (1 / 4))), ?_⟩
    rw [show leafKM (resTree sem meets prep rd rdSide axis corr s0) l = _ from e1, e2, e3]
    erw [e4, e5, e6]
    erw [hcc]
    rw [← hA0, hKh]
    have hKa : (jsem4 sem meets (leafEndM (prep s0) l1) (.inl ⟨2, rd (leafEndM (prep s0) l1 2)⟩)).K j1 =
        onWay4 2 (κ1 • Matrix.vecMulVec y1 (rowAxis (rdSide (leafEndM (prep s0) l1 2) j1)
          (axis (leafEndM (prep s0) l1 2)))) :=
      congrArg (onWay4 2) hK1
    have hKb : (jsem4 sem meets (Function.update (leafEndM (prep s0) l1) 2
          ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1))
        (.inl ⟨3, rd (Function.update (leafEndM (prep s0) l1) 2
          ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3)⟩)).K j2 =
        onWay4 3 (κ2 • Matrix.vecMulVec y2 (rowAxis (rdSide (Function.update (leafEndM (prep s0) l1) 2
          ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3) j2)
          (axis (Function.update (leafEndM (prep s0) l1) 2
          ((sem (leafEndM (prep s0) l1 2) (rd (leafEndM (prep s0) l1 2))).next j1) 3)))) :=
      congrArg (onWay4 3) hK2
    have hMca : (jsem4 sem meets (leafEndM (prep s0) l1) (meetCA (leafEndM (prep s0) l1) hc.1)).K k1 =
        meetK4 0 2 (decide (k1 = 0)) := rfl
    have hMtb : (jsem4 sem meets (leafEndM (prep s0) l1) (meetTB (leafEndM (prep s0) l1) hc.2)).K k2 =
        meetK4 1 3 (decide (k2 = 0)) := rfl
    erw [hKa, hKb, hMca, hMtb]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hasm, smul_smul]
    congr 1
    ring
  · right
    refine ⟨(Kh *ᵥ fun _ => (1 / 2 : ℂ)) h, ?_⟩
    rw [show leafKM (resTree sem meets prep rd rdSide axis corr s0) l = _ from e1, e2]
    show readOut h * (1 * A0) * helpersIn = _
    rw [Matrix.one_mul, ← hA0, hKh, Matrix.mul_assoc, helpersIn, kron1_resIn, readOut_resIn]

/-- The carriers' maps of every tree of the world of two carriers and two helpers sum to one: the helpers at both
sides, the tree run, and the helpers read at their last corners and forgotten. -/
theorem carriers_sum_one (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s0 : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s0) :
    ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut q.2 * leafKM t q.1 * helpersIn)ᴴ *
      (readOut q.2 * leafKM t q.1 * helpersIn) = 1 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ l, ∑ h, (readOut h * leafKM t l * helpersIn)ᴴ * (readOut h * leafKM t l * helpersIn) =
      helpersInᴴ * ((leafKM t l)ᴴ * leafKM t l) * helpersIn := by
    intro l
    have e2 : ∀ h, (readOut h * leafKM t l * helpersIn)ᴴ * (readOut h * leafKM t l * helpersIn) =
        helpersInᴴ * (leafKM t l)ᴴ * ((readOut h)ᴴ * readOut h) * leafKM t l * helpersIn := by
      intro h
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun h _ => e2 h), ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, readOut_sum,
      Matrix.mul_one, Matrix.mul_assoc helpersInᴴ]
  rw [Finset.sum_congr rfl (fun l _ => e l), ← Matrix.sum_mul, ← Matrix.mul_sum,
    leaves_sum_oneM (jsem4_complete sem meets) t, Matrix.mul_one, helpersIn_iso]

/-- **The CZ resource tree on the carriers.** Under the hypotheses of `every_leaf_of_the_resource_tree`, there is a
weight p between nought and one with which the tree acts on the two carriers as CZ, and with the rest of the weight
as nothing at all: for every matrix ρ, the carriers' channel is p · CZ ρ CZᴴ + (1 − p) · ρ. -/
theorem the_resource_tree_acts_on_the_carriers_as_CZ_with_a_weight_p_and_otherwise_leaves_them_as_they_were
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hprep : ∀ s (l : Fin (leafNM (prep s))), ∃ Kh : M4, leafKM (prep s) l = APFTarget.kron (1 : M4) Kh ∧
      ((meets (leafEndM (prep s) l 0) (leafEndM (prep s) l 2) = true ∧
        meets (leafEndM (prep s) l 1) (leafEndM (prep s) l 3) = true) →
        ∃ c : ℂ, (Kh *ᵥ fun _ => (1 / 2 : ℂ)) = c • flatRes (fun _ => 1) (fun _ => 1)))
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (hcorr : ∀ s1 s2 m1 m2 v1 v2 s l, ∃ c : ℂ, leafKM (corr s1 s2 m1 m2 v1 v2 s) l =
      c • (onWay4 1 (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 (fun _ => 1) y)) *
        onWay4 0 (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 (fun _ => 1) x))))
    (s0 : Fin 4 → S) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ ρ : M4,
      ∑ q : Fin (leafNM (resTree sem meets prep rd rdSide axis corr s0)) × (Fin 2 × Fin 2),
        (readOut q.2 * leafKM (resTree sem meets prep rd rdSide axis corr s0) q.1 * helpersIn) * ρ *
          (readOut q.2 * leafKM (resTree sem meets prep rd rdSide axis corr s0) q.1 * helpersIn)ᴴ =
        (p : ℂ) • (czM * ρ * czMᴴ) + ((1 - p : ℝ) : ℂ) • ρ := by
  have hform : ∀ q : Fin (leafNM (resTree sem meets prep rd rdSide axis corr s0)) × (Fin 2 × Fin 2),
      ∃ (b : Bool) (c : ℂ), readOut q.2 * leafKM (resTree sem meets prep rd rdSide axis corr s0) q.1 * helpersIn =
        c • (if b then czM else 1) := by
    intro q
    rcases every_leaf_of_the_resource_tree sem meets prep rd rdSide axis corr hprep hrd hax hcorr s0 q.1 q.2 with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨true, c, by rw [hc, if_pos rfl]⟩
    · exact ⟨false, c, by rw [hc]; simp⟩
  choose b c hbc using hform
  have hsum := carriers_sum_one sem meets (resTree sem meets prep rd rdSide axis corr s0)
  have hK : ∀ q : Fin (leafNM (resTree sem meets prep rd rdSide axis corr s0)) × (Fin 2 × Fin 2),
      (c q • (if b q then czM else 1))ᴴ * (c q • (if b q then czM else 1)) =
        ((Complex.normSq (c q) : ℝ) : ℂ) • (1 : M4) := by
    intro q
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
    congr 1
    split_ifs
    · exact czM_unitary
    · simp
  simp only [hbc, hK] at hsum
  rw [← Finset.sum_smul] at hsum
  have htot : (∑ q, Complex.normSq (c q) : ℝ) = 1 := by
    have h00 := congrFun (congrFun hsum (0, 0)) (0, 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact_mod_cast h00
  refine ⟨∑ q, if b q then Complex.normSq (c q) else 0, Finset.sum_nonneg (fun q _ => by
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_refl 0), ?_, fun ρ => ?_⟩
  · rw [← htot]
    refine Finset.sum_le_sum (fun q _ => ?_)
    split_ifs
    · exact le_refl _
    · exact Complex.normSq_nonneg _
  · have h1p : (1 - ∑ q, (if b q then Complex.normSq (c q) else 0) : ℝ) =
        ∑ q, if b q then 0 else Complex.normSq (c q) := by
      rw [← htot, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      split_ifs <;> ring
    rw [h1p]
    simp only [hbc]
    have e : ∀ q : Fin (leafNM (resTree sem meets prep rd rdSide axis corr s0)) × (Fin 2 × Fin 2),
        (c q • (if b q then czM else 1)) * ρ * (c q • (if b q then czM else 1))ᴴ =
          (((if b q then Complex.normSq (c q) else 0 : ℝ) : ℂ)) • (czM * ρ * czMᴴ) +
            (((if b q then 0 else Complex.normSq (c q) : ℝ) : ℂ)) • ρ := by
      intro q
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hn : star (c q) * c q = ((Complex.normSq (c q) : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      rw [hn]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun q _ => e q), Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
    push_cast
    rfl

end Tree

end APFSib.ResWorldThm
