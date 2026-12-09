/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_world_of_two_pairs_with_meetings_has_complete_instruments_its_process_trees_give_the_carriers_maps_summing_to_one_and_act_on_the_joint_through_them
title: The world of two pairs with meetings has complete instruments; its process trees give the two carriers maps
 summing to one, the helper forgotten; and they act on the two pairs' joint through those maps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: This seat's Def of the world of two pairs with meetings (APFSib.MeetWorld, filed with MSG_280), on the
 author's word of 2026-11-30 08:00 (RULING of 08:01) and 06:42 (RULING of 06:45). This seat's two pairs side by side
 (APFSib.TwoPairs, row 176): the joint's representation of rank four, its density rhoJ and its corners. The builder's
 pass 305 (APFOne.TreeMixThm): the act number by number and its proof, carried here to joints of the two carriers.
status: THEOREMS, on the SUPPLIED world of the Def, with its two readings (R1) and (R2) as the Def names them.
statement:
 1. onWay_zero, onWay_one_way, onWay_two, onWay_complete: a map on one number is that map on its factor, and an
    instrument of the one world on any number is complete on the three.
 2. meetK_ct, meetK_sq, meetK_sum, jsem_complete: the mark of the pair made by a meeting is two projectors summing to
    one, so every instrument of the world of two pairs with meetings is complete.
 3. leaves_sum_one8, helperIn_iso, readHelper_sum, carrier_sum_one, and
    every_process_tree_of_the_world_of_two_pairs_with_meetings_gives_the_two_carriers_maps_summing_to_one.
 4. rhoJ_jmixAct: where every carriers' map leaves of every joint a rational share of its weight as a multiple of a
    joint, a tree's act on a mixture is, read on the corners, the sum of K ρ Kᴴ over its carriers' maps.
 5. gf_mul to gf_carrierK, shares_of_gform4: a rational-sized scalar times a Gaussian matrix is kept by every step,
    and such a carriers' map leaves the shares 4 asks for.
 6. the_world_of_two_pairs_with_meetings_acts_on_the_joint_through_the_carriers_maps: where the one world's branch
    maps are rational-sized scalars times Gaussian matrices, the process trees from any situation of the three numbers
    meet ProcessRep, item (vi), for the joint's representation of rank four of row 176.
note: That the one world's branch maps are of that form is the builder's pass 305 (gadgetRaw_gform, xreadRaw_gform,
 quarterRaw_gform and the weak gadget's); it is a hypothesis here, not restated. Nothing here says the processes
 come near any unitary; that is U2's. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfTwoPairsWithMeetingsThreeNumbersAndAFreeWayTheirInstrumentsProcessTreesAndTheirActOnTheCarriersWithTheHelperPreparedAndForgotten
import Theorems.Thm_APFSib_two_pairs_side_by_side_each_a_carrier_with_its_own_partner_have_a_composite_representation_with_a_unitary_isometry_whose_parts_meet_the_closure_reading

set_option autoImplicit false

open Matrix APFSib.Fragment APFSib.Steering APFSib.MeetWorld

namespace APFSib.MeetWorldThm

section Kron

variable {a b c d e f : Type}

theorem kron_mul [Fintype b] [Fintype d] (A : Matrix a b ℂ) (B : Matrix c d ℂ) (C : Matrix b e ℂ) (D : Matrix d f ℂ) :
    APFTarget.kron A B * APFTarget.kron C D = APFTarget.kron (A * C) (B * D) := by
  ext p q
  simp only [Matrix.mul_apply, APFTarget.kron, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

theorem kron_ct (A : Matrix a b ℂ) (B : Matrix c d ℂ) : (APFTarget.kron A B)ᴴ = APFTarget.kron Aᴴ Bᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, APFTarget.kron, star_mul']

theorem kron_one [Fintype b] [Fintype d] [DecidableEq b] [DecidableEq d] :
    APFTarget.kron (1 : Matrix b b ℂ) (1 : Matrix d d ℂ) = 1 := by
  ext p q
  simp only [APFTarget.kron, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem kron_sum_left {ι : Type} (u : Finset ι) (B : Matrix c d ℂ) (F : ι → Matrix a b ℂ) :
    APFTarget.kron (∑ i ∈ u, F i) B = ∑ i ∈ u, APFTarget.kron (F i) B := by
  ext p q
  simp only [APFTarget.kron, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum_right {ι : Type} (u : Finset ι) (A : Matrix a b ℂ) (F : ι → Matrix c d ℂ) :
    APFTarget.kron A (∑ i ∈ u, F i) = ∑ i ∈ u, APFTarget.kron A (F i) := by
  ext p q
  simp only [APFTarget.kron, Matrix.sum_apply, Finset.mul_sum]

end Kron

theorem onWay_zero (K : M2) : onWay 0 K = APFTarget.kron (APFTarget.kron K (1 : M2)) (1 : M2) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [onWay, side, APFTarget.kron, Fin.forall_fin_succ]

theorem onWay_one_way (K : M2) : onWay 1 K = APFTarget.kron (APFTarget.kron (1 : M2) K) (1 : M2) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [onWay, side, APFTarget.kron, Fin.forall_fin_succ]

theorem onWay_two (K : M2) : onWay 2 K = APFTarget.kron (APFTarget.kron (1 : M2) (1 : M2)) K := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [onWay, side, APFTarget.kron, Fin.forall_fin_succ]

/-- A local instrument's maps on the three numbers sum to one where its maps on its own number do. -/
theorem onWay_complete (i : Fin 3) {n : ℕ} (K : Fin n → M2) (h : ∑ j, (K j)ᴴ * K j = 1) :
    ∑ j, (onWay i (K j))ᴴ * onWay i (K j) = 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, onWay_zero, kron_ct, kron_mul, Matrix.one_mul, Matrix.conjTranspose_one]
    rw [← kron_sum_left, ← kron_sum_left, h, kron_one, kron_one]
  · simp only [Fin.mk_one, Fin.isValue, onWay_one_way, kron_ct, kron_mul, Matrix.one_mul,
      Matrix.conjTranspose_one]
    rw [← kron_sum_left, ← kron_sum_right, h, kron_one, kron_one]
  · simp only [Fin.reduceFinMk, onWay_two, kron_ct, kron_mul, Matrix.one_mul,
      Matrix.conjTranspose_one]
    rw [← kron_sum_right, h, kron_one, kron_one]

theorem meetK_ct (i j : Fin 3) (b : Bool) : (meetK i j b)ᴴ = meetK i j b := by
  ext x y
  simp only [meetK, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem meetK_sq (i j : Fin 3) (b : Bool) : meetK i j b * meetK i j b = meetK i j b := by
  simp only [meetK, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

theorem meetK_sum (i j : Fin 3) : meetK i j true + meetK i j false = 1 := by
  ext x y
  simp only [meetK, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases h : side i x = side j x <;> simp [h]
  · simp [hxy]

variable {S : Type} {A : S → Type}

/-- Every instrument of the world of two pairs with meetings is complete: its maps sum to one. -/
theorem jsem_complete (sem : ∀ s, A s → Inst S) (s : Fin 3 → S) (a : JAct A s) :
    ∑ j, ((jsem sem s a).K j)ᴴ * (jsem sem s a).K j = 1 := by
  rcases a with ⟨i, a⟩ | ⟨⟨i, j⟩, hij⟩
  · exact onWay_complete i (sem (s i) a).K (sem (s i) a).sum_one
  · show ∑ k : Fin 2, (meetK i j (decide (k = 0)))ᴴ * meetK i j (decide (k = 0)) = 1
    rw [Fin.sum_univ_two]
    simp only [meetK_ct, meetK_sq]
    simpa using meetK_sum i j

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → Inst8 J}

/-- Where every instrument is complete, the maps along a process tree's leaves sum to one. -/
theorem leaves_sum_one8 (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J}
    (t : Tree8 B isem s) : ∑ l, (leafK8 t l)ᴴ * leafK8 t l = 1 := by
  induction t with
  | done s =>
    show ∑ l : Fin 1, (1 : M8)ᴴ * 1 = 1
    simp
  | step s b child ih =>
    have : ∑ l, (leafK8 (Tree8.step s b child) l)ᴴ * leafK8 (Tree8.step s b child) l =
        ∑ j, ((isem s b).K j)ᴴ * (∑ l, (leafK8 (child j) l)ᴴ * leafK8 (child j) l) * (isem s b).K j := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      rw [show (∑ j, ∑ l, ((isem s b).K j)ᴴ * ((leafK8 (child j) l)ᴴ * leafK8 (child j) l) * (isem s b).K j) =
          ∑ p : (j : Fin (isem s b).n) × Fin (leafN8 (child j)),
            ((isem s b).K p.1)ᴴ * ((leafK8 (child p.1) p.2)ᴴ * leafK8 (child p.1) p.2) * (isem s b).K p.1
          from (Fintype.sum_sigma (fun p : (j : Fin (isem s b).n) × Fin (leafN8 (child j)) =>
            ((isem s b).K p.1)ᴴ * ((leafK8 (child p.1) p.2)ᴴ * leafK8 (child p.1) p.2) * (isem s b).K p.1)).symm]
      show ∑ l : Fin (∑ j, leafN8 (child j)), _ = _
      refine (Fintype.sum_equiv (finSigmaFinEquiv (n := fun j => leafN8 (child j))) _ _ (fun x => ?_)).symm
      simp only [leafK8, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [Equiv.symm_apply_apply]
    rw [this]
    simp only [ih, Matrix.mul_one]
    exact hc s b

theorem sqrt_two_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem helperIn_iso : helperInᴴ * helperIn = 1 := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
    simp [helperIn, Matrix.mul_apply, Fintype.sum_prod_type, sqrt_two_inv_sq] <;> norm_num

theorem readHelper_sum : ∑ h, (readHelper h)ᴴ * readHelper h = 1 := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [readHelper, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Where every instrument is complete, the two carriers' maps of a process tree, the helper prepared at both sides
and read at its last side, sum to one. -/
theorem carrier_sum_one (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J}
    (t : Tree8 B isem s) : ∑ q, (carrierK t q)ᴴ * carrierK t q = 1 := by
  have e1 : ∑ q, (carrierK t q)ᴴ * carrierK t q =
      ∑ p : Fin (leafN8 t) × Fin 2,
        (readHelper p.2 * leafK8 t p.1 * helperIn)ᴴ * (readHelper p.2 * leafK8 t p.1 * helperIn) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun q => rfl)
  have e2 : ∀ l, ∑ h, (readHelper h * leafK8 t l * helperIn)ᴴ * (readHelper h * leafK8 t l * helperIn) =
      helperInᴴ * ((leafK8 t l)ᴴ * leafK8 t l) * helperIn := by
    intro l
    have e3 : ∀ h, (readHelper h * leafK8 t l * helperIn)ᴴ * (readHelper h * leafK8 t l * helperIn) =
        helperInᴴ * (leafK8 t l)ᴴ * ((readHelper h)ᴴ * readHelper h) * leafK8 t l * helperIn := by
      intro h
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun h _ => e3 h), ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum,
      readHelper_sum, Matrix.mul_one, Matrix.mul_assoc helperInᴴ]
  rw [e1, Fintype.sum_prod_type, Finset.sum_congr rfl (fun l _ => e2 l), ← Matrix.sum_mul, ← Matrix.mul_sum,
    leaves_sum_one8 hc t, Matrix.mul_one, helperIn_iso]

/-- Every process tree of the world of two pairs with meetings gives the two carriers maps summing to one: the
helper prepared at both sides, the tree run, and the helper's last side forgotten. -/
theorem every_process_tree_of_the_world_of_two_pairs_with_meetings_gives_the_two_carriers_maps_summing_to_one
    (sem : ∀ s, A s → Inst S) (s0 : Fin 3 → S) (t : Tree8 (JAct A) (jsem sem) s0) :
    ∑ q, (carrierK t q)ᴴ * carrierK t q = 1 :=
  carrier_sum_one (jsem_complete sem) t

section Act

open APFSib.JointBridge

theorem rhoJ_eq (σ : JMix) : rhoJ σ =
    ∑ i, ((((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) : ℝ) : ℂ) • ketN (jvec (σ.2.1 i).2) := by
  ext k l
  simp [rhoJ, Matrix.sum_apply]

theorem ketN_smul (c : ℂ) (y : Fin 4 → ℂ) : ketN (c • y) = ((Complex.normSq c : ℝ) : ℂ) • ketN y := by
  ext k l
  simp only [ketN, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

theorem ad_ketN (L : Matrix (Fin 4) (Fin 4) ℂ) (y : Fin 4 → ℂ) : L * ketN y * Lᴴ = ketN (L *ᵥ y) := by
  ext k l
  simp only [ketN, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_four,
    star_add, star_mul', RCLike.star_def]
  ring

theorem ad_sum_smulN {ι : Type} [Fintype ι] (L : Matrix (Fin 4) (Fin 4) ℂ) (c : ι → ℂ)
    (M : ι → Matrix (Fin 4) (Fin 4) ℂ) : L * (∑ i, c i • M i) * Lᴴ = ∑ i, c i • (L * M i * Lᴴ) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem nsq4_smul (c : ℂ) (y : Fin 4 → ℂ) :
    ∑ k, Complex.normSq ((c • y) k) = Complex.normSq c * ∑ k, Complex.normSq (y k) := by
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem component4 (w r : ℚ) (v u : APFPaper6.TwoWays.Joint2) (y : Fin 4 → ℂ) (c : ℂ) (hv : jweight v ≠ 0)
    (hu : jweight u ≠ 0) (hr : (r : ℝ) * (jweight v : ℝ) = ∑ k, Complex.normSq (y k)) (hy : y = c • jvec u) :
    ((((w * r : ℚ) : ℝ) / (jweight u : ℝ) : ℝ) : ℂ) • ketN (jvec u) =
      ((((w : ℝ) / (jweight v : ℝ)) : ℝ) : ℂ) • ketN y := by
  have hv' := jweight_pos v hv
  have hu' := jweight_pos u hu
  rw [hy, ketN_smul, smul_smul]
  rw [hy, nsq4_smul, normSq_jvec] at hr
  congr 1
  push_cast
  field_simp
  have : ((r : ℝ) : ℂ) * ((jweight v : ℝ) : ℂ) = ((Complex.normSq c : ℝ) : ℂ) * ((jweight u : ℝ) : ℂ) := by
    exact_mod_cast hr
  push_cast at this
  linear_combination (w : ℂ) * this

theorem submatrix_mulVec_jvec (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (v : APFPaper6.TwoWays.Joint2) :
    (M.submatrix corners.symm corners.symm) *ᵥ jvec v = fun k => (M *ᵥ APFSib.Place.toC v) (corners.symm k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, jvec]
  exact Equiv.sum_comp corners.symm (fun x => M (corners.symm k) x * APFSib.Place.toC v x)

theorem nsq_corners (x : Fin 2 × Fin 2 → ℂ) :
    ∑ k : Fin 4, Complex.normSq (x (corners.symm k)) = ∑ c, Complex.normSq (x c) :=
  Equiv.sum_comp corners.symm (fun c => Complex.normSq (x c))

theorem nsq_toC (v : APFPaper6.TwoWays.Joint2) :
    ∑ c, Complex.normSq (APFSib.Place.toC v c) = (jweight v : ℝ) := by
  rw [← normSq_jvec, ← nsq_corners]
  rfl

theorem nsq_carriers {ι : Type} [Fintype ι] (K : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h : ∑ q, (K q)ᴴ * K q = 1) (X : Fin 2 × Fin 2 → ℂ) :
    ∑ q, ∑ c, Complex.normSq ((K q *ᵥ X) c) = ∑ c, Complex.normSq (X c) := by
  have e : ∀ q, ∑ c, Complex.normSq ((K q *ᵥ X) c) = (star X ⬝ᵥ (((K q)ᴴ * K q) *ᵥ X)).re := by
    intro q
    rw [← APFSib.TwoPairs.form_one_re, APFSib.TwoPairs.form_mulVec, Matrix.mul_one]
  rw [Finset.sum_congr rfl (fun q _ => e q), ← Complex.re_sum, APFSib.TwoPairs.form_finsum, h,
    APFSib.TwoPairs.form_one_re]

theorem leafShareJ_spec (x : Fin 2 × Fin 2 → ℂ) (v : APFPaper6.TwoWays.Joint2)
    (h : ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (jweight v : ℝ) = ∑ c, Complex.normSq (x c)) :
    0 ≤ leafShareJ x v ∧ (leafShareJ x v : ℝ) * (jweight v : ℝ) = ∑ c, Complex.normSq (x c) := by
  unfold leafShareJ
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem leafNumJ_spec (x : Fin 2 × Fin 2 → ℂ)
    (h : ∃ u : APFPaper6.TwoWays.Joint2, jweight u ≠ 0 ∧ ∃ c : ℂ, x = c • APFSib.Place.toC u) :
    jweight (leafNumJ x) ≠ 0 ∧ ∃ c : ℂ, x = c • APFSib.Place.toC (leafNumJ x) := by
  unfold leafNumJ
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Where every carriers' map of a tree leaves of every joint of weight other than nought a rational share of its
weight, as a multiple of a joint, the tree acts on a mixture's matrix through the carriers' maps, read on the corners
in row. -/
theorem rhoJ_jmixAct (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J} (t : Tree8 B isem s)
    (σ : JMix)
    (hX : ∀ v : APFPaper6.TwoWays.Joint2, jweight v ≠ 0 → ∀ q,
      (∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (jweight v : ℝ) =
        ∑ c, Complex.normSq ((carrierK t q *ᵥ APFSib.Place.toC v) c)) ∧
      (∃ u : APFPaper6.TwoWays.Joint2, jweight u ≠ 0 ∧ ∃ c : ℂ,
        carrierK t q *ᵥ APFSib.Place.toC v = c • APFSib.Place.toC u)) :
    rhoJ (jmixAct t σ) = ∑ q, (carrierK t q).submatrix corners.symm corners.symm * rhoJ σ *
      ((carrierK t q).submatrix corners.symm corners.symm)ᴴ := by
  obtain ⟨m, c, hpos, hsum⟩ := σ
  have hshare : ∀ i, ∑ q, leafShareJ (carrierK t q *ᵥ APFSib.Place.toC (c i).2) (c i).2 = 1 := by
    intro i
    have hv := (hpos i).2
    have h1 : ((∑ q, leafShareJ (carrierK t q *ᵥ APFSib.Place.toC (c i).2) (c i).2 : ℚ) : ℝ) *
        (jweight (c i).2 : ℝ) = (jweight (c i).2 : ℝ) := by
      push_cast
      rw [Finset.sum_mul]
      simp only [fun q => (leafShareJ_spec _ _ (hX _ hv q).1).2]
      rw [nsq_carriers _ (carrier_sum_one hc t), nsq_toC]
    have h2 : ((∑ q, leafShareJ (carrierK t q *ᵥ APFSib.Place.toC (c i).2) (c i).2 : ℚ) : ℝ) = 1 := by
      have := jweight_pos _ hv
      field_simp at h1
      nlinarith [h1]
    exact_mod_cast h2
  have hT : ∑ k, jmixQ t ⟨m, c, hpos, hsum⟩ k = 1 := by
    unfold jmixQ
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin m × Fin (leafN8 t * 2) =>
        (c p.1).1 * leafShareJ (carrierK t p.2 *ᵥ APFSib.Place.toC (c p.1).2) (c p.1).2)
      (fun k => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hshare, mul_one]
    exact hsum
  unfold jmixAct
  rw [dif_pos (by rw [hT]; norm_num)]
  rw [rhoJ_eq, rhoJ_eq]
  simp only [hT, div_one]
  refine (Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin m × Fin (leafN8 t * 2) =>
      (((((c p.1).1 * leafShareJ (carrierK t p.2 *ᵥ APFSib.Place.toC (c p.1).2) (c p.1).2 : ℚ) : ℝ) /
        (jweight (leafNumJ (carrierK t p.2 *ᵥ APFSib.Place.toC (c p.1).2)) : ℝ) : ℝ) : ℂ) •
        ketN (jvec (leafNumJ (carrierK t p.2 *ᵥ APFSib.Place.toC (c p.1).2))))
    (fun k => rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [ad_sum_smulN]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ad_ketN, submatrix_mulVec_jvec]
  have hv := (hpos i).2
  obtain ⟨hu, cc, hcc⟩ := leafNumJ_spec _ (hX _ hv q).2
  refine component4 _ _ _ _ _ cc hv hu ?_ ?_
  · rw [nsq_corners]
    exact (leafShareJ_spec _ _ (hX _ hv q).1).2
  · funext k
    have hk := congrFun hcc (corners.symm k)
    show (carrierK t q *ᵥ APFSib.Place.toC (c i).2) (corners.symm k) = _
    rw [hk]
    rfl

end Act

section Gauss

theorem gf_mul {a b c : Type} [Fintype b] (K1 : Matrix a b ℂ) (K2 : Matrix b c ℂ)
    (h1 : ∃ (lam : ℂ) (r : ℚ) (G : Matrix a b ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K1 = lam • G)
    (h2 : ∃ (lam : ℂ) (r : ℚ) (G : Matrix b c ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K2 = lam • G) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix a c ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K1 * K2 = lam • G := by
  obtain ⟨l1, r1, G1, hr1, hG1, rfl⟩ := h1
  obtain ⟨l2, r2, G2, hr2, hG2, rfl⟩ := h2
  choose z1 hz1 using hG1
  choose z2 hz2 using hG2
  refine ⟨l1 * l2, r1 * r2, G1 * G2, by rw [Complex.normSq_mul, hr1, hr2]; push_cast; ring,
    fun i j => ⟨∑ k, z1 i k * z2 k j, ?_⟩, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩
  simp only [Matrix.mul_apply, hz1, hz2, map_sum, map_mul]

theorem gf_one {a : Type} [Fintype a] [DecidableEq a] :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix a a ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (1 : Matrix a a ℂ) = lam • G := by
  refine ⟨1, 1, 1, by simp, fun i j => ?_, by simp⟩
  by_cases hij : i = j
  · exact ⟨1, by subst hij; simp⟩
  · exact ⟨0, by simp [Matrix.one_apply_ne hij]⟩

theorem gf_onWay (i : Fin 3) (K : M2)
    (h : ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K = lam • G) :
    ∃ (lam : ℂ) (r : ℚ) (G : M8), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ onWay i K = lam • G := by
  obtain ⟨lam, r, G, hr, hG, rfl⟩ := h
  refine ⟨lam, r, onWay i G, hr, fun x y => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hG (side i x) (side i y)
    by_cases hc : ∀ k : Fin 3, k ≠ i → side k x = side k y
    · exact ⟨z, by simp only [onWay, Matrix.of_apply, if_pos hc, mul_one, hz]⟩
    · exact ⟨0, by simp only [onWay, Matrix.of_apply, if_neg hc, mul_zero, map_zero]⟩
  · ext x y
    simp only [onWay, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem gf_meetK (i j : Fin 3) (b : Bool) :
    ∃ (lam : ℂ) (r : ℚ) (G : M8), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ meetK i j b = lam • G := by
  refine ⟨1, 1, meetK i j b, by simp, fun x y => ?_, by simp⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases h : decide (side i x = side j x) = b
    · exact ⟨1, by simp only [meetK, Matrix.diagonal_apply_eq, if_pos h, map_one]⟩
    · exact ⟨0, by simp only [meetK, Matrix.diagonal_apply_eq, if_neg h, map_zero]⟩
  · exact ⟨0, by simp only [meetK, Matrix.diagonal_apply_ne _ hxy, map_zero]⟩

theorem gf_helperIn :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W3 (Fin 2 × Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ helperIn = lam • G := by
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 1 / 2, Matrix.of fun x y => if x.1.1 = y.1 ∧ x.2 = y.2 then 1 else 0,
    ?_, fun x y => ?_, ?_⟩
  · rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · by_cases h : x.1.1 = y.1 ∧ x.2 = y.2
    · exact ⟨1, by simp only [Matrix.of_apply, if_pos h, map_one]⟩
    · exact ⟨0, by simp only [Matrix.of_apply, if_neg h, map_zero]⟩
  · ext x y
    simp only [helperIn, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

theorem gf_readHelper (h : Fin 2) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2 × Fin 2) W3 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ readHelper h = lam • G := by
  refine ⟨1, 1, readHelper h, by simp, fun y x => ?_, by simp⟩
  by_cases hc : x.1.1 = y.1 ∧ x.2 = y.2 ∧ x.1.2 = h
  · exact ⟨1, by simp only [readHelper, Matrix.of_apply, if_pos hc, map_one]⟩
  · exact ⟨0, by simp only [readHelper, Matrix.of_apply, if_neg hc, map_zero]⟩

/-- Where every branch map of the one world is a rational-sized scalar times a Gaussian matrix, so is every map of
every instrument of the world of two pairs with meetings. -/
theorem gf_jsem (sem : ∀ s, A s → Inst S)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (s : Fin 3 → S) (a : JAct A s) (j : Fin (jsem sem s a).n) :
    ∃ (lam : ℂ) (r : ℚ) (G : M8), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (jsem sem s a).K j = lam • G := by
  rcases a with ⟨i, a⟩ | ⟨⟨i, i'⟩, hii⟩
  · exact gf_onWay i _ (hG (s i) a j)
  · exact gf_meetK i i' _

theorem gf_leafK8
    (hG : ∀ s (b : B s) j, ∃ (lam : ℂ) (r : ℚ) (G : M8), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (isem s b).K j = lam • G)
    {s : J} (t : Tree8 B isem s) (l : Fin (leafN8 t)) :
    ∃ (lam : ℂ) (r : ℚ) (G : M8), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ leafK8 t l = lam • G := by
  induction t with
  | done s => exact gf_one
  | step s b child ih => exact gf_mul _ _ (ih _ _) (hG _ _ _)

theorem gf_carrierK
    (hG : ∀ s (b : B s) j, ∃ (lam : ℂ) (r : ℚ) (G : M8), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (isem s b).K j = lam • G)
    {s : J} (t : Tree8 B isem s) (q : Fin (leafN8 t * 2)) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ carrierK t q = lam • G :=
  gf_mul _ _ (gf_mul _ _ (gf_readHelper _) (gf_leafK8 hG t _)) gf_helperIn

end Gauss

section Shares

open APFSib.JointBridge

theorem toC_gauss (v : APFPaper6.TwoWays.Joint2) :
    ∃ zv : Fin 2 × Fin 2 → GaussianInt, APFSib.Place.toC v = fun c => GaussianInt.toComplex (zv c) := by
  refine ⟨fun c => if c.1 = 0 then (if c.2 = 0 then ⟨v.1.r, v.1.x⟩ else ⟨v.1.y, v.1.z⟩)
    else (if c.2 = 0 then ⟨v.2.r, v.2.x⟩ else ⟨v.2.y, v.2.z⟩), ?_⟩
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [APFSib.Place.toC, APFSib.Place.cpart]

theorem gauss_toC (y : Fin 2 × Fin 2 → GaussianInt) :
    (fun c => GaussianInt.toComplex (y c)) =
      APFSib.Place.toC (⟨(y (0, 0)).re, (y (0, 0)).im, (y (0, 1)).re, (y (0, 1)).im⟩,
        ⟨(y (1, 0)).re, (y (1, 0)).im, (y (1, 1)).re, (y (1, 1)).im⟩) := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [APFSib.Place.toC, APFSib.Place.cpart]

theorem toC_eq_zero (u : APFPaper6.TwoWays.Joint2) (h : jweight u = 0) : APFSib.Place.toC u = 0 := by
  obtain ⟨⟨r1, x1, y1, z1⟩, ⟨r2, x2, y2, z2⟩⟩ := u
  simp only [jweight, APFPaper6.TurnRule3.weight] at h
  have p1 := sq_nonneg r1
  have p2 := sq_nonneg x1
  have p3 := sq_nonneg y1
  have p4 := sq_nonneg z1
  have p5 := sq_nonneg r2
  have p6 := sq_nonneg x2
  have p7 := sq_nonneg y2
  have p8 := sq_nonneg z2
  have h1 : r1 = 0 := by nlinarith
  have h2 : x1 = 0 := by nlinarith
  have h3 : y1 = 0 := by nlinarith
  have h4 : z1 = 0 := by nlinarith
  have h5 : r2 = 0 := by nlinarith
  have h6 : x2 = 0 := by nlinarith
  have h7 : y2 = 0 := by nlinarith
  have h8 : z2 = 0 := by nlinarith
  subst h1 h2 h3 h4 h5 h6 h7 h8
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [APFSib.Place.toC, APFSib.Place.cpart]

theorem nsqJ_smul (c : ℂ) (x : Fin 2 × Fin 2 → ℂ) :
    ∑ k, Complex.normSq ((c • x) k) = Complex.normSq c * ∑ k, Complex.normSq (x k) := by
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- A carriers' map that is a rational-sized scalar times a Gaussian matrix leaves of every joint of weight other than
nought a rational share of its weight, as a multiple of a joint. -/
theorem shares_of_gform4 (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hK : ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K = lam • G)
    (v : APFPaper6.TwoWays.Joint2) (hv : jweight v ≠ 0) :
    (∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (jweight v : ℝ) = ∑ c, Complex.normSq ((K *ᵥ APFSib.Place.toC v) c)) ∧
    (∃ u : APFPaper6.TwoWays.Joint2, jweight u ≠ 0 ∧ ∃ c : ℂ, K *ᵥ APFSib.Place.toC v = c • APFSib.Place.toC u) := by
  obtain ⟨lam, r, G, hr, hG, rfl⟩ := hK
  choose z hz using hG
  obtain ⟨zv, hzv⟩ := toC_gauss v
  set y : Fin 2 × Fin 2 → GaussianInt := fun i => ∑ k, z i k * zv k with hy
  set u : APFPaper6.TwoWays.Joint2 := (⟨(y (0, 0)).re, (y (0, 0)).im, (y (0, 1)).re, (y (0, 1)).im⟩,
        ⟨(y (1, 0)).re, (y (1, 0)).im, (y (1, 1)).re, (y (1, 1)).im⟩) with hu
  have hGv : G *ᵥ APFSib.Place.toC v = APFSib.Place.toC u := by
    rw [hu, ← gauss_toC, hzv]
    funext i
    simp [Matrix.mulVec, dotProduct, hz, hy, map_mul]
  have hKv : (lam • G) *ᵥ APFSib.Place.toC v = lam • APFSib.Place.toC u := by
    rw [Matrix.smul_mulVec, hGv]
  have hr0 : (0 : ℝ) ≤ r := by rw [← hr]; exact Complex.normSq_nonneg _
  have hwv := jweight_pos v hv
  by_cases hu0 : jweight u = 0
  · have hx : (lam • G) *ᵥ APFSib.Place.toC v = 0 := by rw [hKv, toC_eq_zero u hu0, smul_zero]
    refine ⟨⟨0, le_refl 0, ?_⟩, ⟨jone, by decide, 0, by rw [hx, zero_smul]⟩⟩
    rw [hx]
    simp
  · have hwu : (0 : ℝ) ≤ (jweight u : ℝ) := (jweight_pos u hu0).le
    refine ⟨⟨r * jweight u / jweight v, ?_, ?_⟩, ⟨u, hu0, lam, hKv⟩⟩
    · have : (0 : ℚ) ≤ r := by exact_mod_cast hr0
      have hwvq : (0 : ℚ) < jweight v := by exact_mod_cast hwv
      have hwuq : (0 : ℚ) ≤ jweight u := by exact_mod_cast hwu
      positivity
    · rw [hKv, nsqJ_smul, nsq_toC, hr]
      push_cast
      field_simp

end Shares

section Rep

open APFSib.JointBridge

theorem ct_eq4 (M : Matrix (Fin 4) (Fin 4) ℂ) : APFTarget.ct M = Mᴴ := by
  ext i j
  rfl

theorem carrier_sum_one_corners (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s : J}
    (t : Tree8 B isem s) :
    ∑ q, ((carrierK t q).submatrix corners.symm corners.symm)ᴴ *
      (carrierK t q).submatrix corners.symm corners.symm = 1 := by
  have h := carrier_sum_one hc t
  ext k l
  have hkl := congrFun (congrFun h (corners.symm k)) (corners.symm l)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply] at hkl ⊢
  rw [APFSib.TwoPairs.one_corners k l, ← hkl]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact Equiv.sum_comp corners.symm
    (fun x => star (carrierK t q x (corners.symm k)) * carrierK t q x (corners.symm l))

/-- Where every branch map of the one world is a rational-sized scalar times a Gaussian matrix, every process tree
of the world of two pairs with meetings acts on the two pairs' joint, in its representation of rank four, through the
carriers' maps: the helper prepared at both sides, the tree run, the helper's last side forgotten. Item (vi) on the
joint. -/
theorem the_world_of_two_pairs_with_meetings_acts_on_the_joint_through_the_carriers_maps
    (sem : ∀ s, A s → Inst S)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (s0 : Fin 3 → S) :
    APFTarget.ProcessRep
      ({ n := 4
         ρ := rhoJ
         e := fun x => Matrix.of fun k l =>
           APFTarget.kron (APFSib.Fragment.eff x.1) (APFSib.Fragment.eff x.2) (corners.symm k) (corners.symm l)
         effects_pos := fun x => APFSib.TwoPairs.pairEff_pos x.1 x.2
         states_density := jstates_density
         meas_sum := fun m => APFSib.TwoPairs.pair_meas_sum m.1.2 m.2.2
         weight_trace := fun σ x => APFSib.TwoPairs.pair_weight_trace σ x } :
        APFTarget.SoundRep (APFSib.TwoPairs.pairFragment A sem (s0 0) A sem (s0 2)))
      (meetProcs sem s0) := by
  intro t
  refine ⟨leafN8 t * 2, fun q => (carrierK t q).submatrix corners.symm corners.symm, ?_, fun σ => ?_⟩
  · simp only [ct_eq4]
    exact carrier_sum_one_corners (jsem_complete sem) t
  · simp only [ct_eq4]
    exact rhoJ_jmixAct (jsem_complete sem) t σ
      (fun v hv q => shares_of_gform4 _ (gf_carrierK (gf_jsem sem hG) t q) v hv)

end Rep

end APFSib.MeetWorldThm
