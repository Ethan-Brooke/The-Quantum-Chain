/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_two_pairs_side_by_side_each_a_carrier_with_its_own_partner_have_a_composite_representation_with_a_unitary_isometry_whose_parts_meet_the_closure_reading
title: Two pairs side by side, each a carrier with its own partner, have a composite representation with a unitary
 isometry whose parts meet the closure reading; so do two copies of the one world
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 07:09 Pacific: "Consult the physics - answer is obvious", on this
 seat's NOTE of 06:56. Read here as: every carrier brings its own partner, so a composite is two pairs side by side,
 each pair's runs acting on its own carrier's factor (the author's ruling of 2026-11-19: two ways meet only at the
 same place with the same heading). This seat's Def of 07:14 (two pairs side by side). This seat's rows 116 (the
 joint bridge's mixtures and their density) and 111 (composite_from_reindexed_kronecker). This seat's M4 (row 171),
 whose closure proof and world instance this one follows step for step.
status: PROVED, from the files named; no hypothesis beyond the Def's supplied composite.
statement: in words.
 1. (kron_mul, kron_ct, kron_one_one, kron_zero_right, kron_zero_left, kron_sum_right, kron_sum_left, form_mulVec,
    form_finsum, form_one_re) Kronecker products multiply, take adjoints and sum factor by factor; a matrix acting on
    a joint vector moves into the form.
 2. (weight2_eq, weight12_eq, weight2_nonneg, weight12_nonneg) The weight a pair of trees gives a joint vector, each
    run on its own carrier's factor, is the form of the Kronecker product of their effects, and is never negative.
 3. (form_corners, one_sub_kron, one_corners, pairEff_pos, pair_meas_sum, pair_weight_trace) On the four corners in
    row, a pair of trees' matrix is a positive contraction; a pair of labelled trees' outcome matrices sum to one; and
    the world's weight of a pair of trees on a mixture of joints is the real part of the trace of their product.
 4. (two_pairs_have_a_composite_representation) Two pairs side by side have a composite representation with a unitary
    isometry, whose parts are each pair's representation of its labelled trees, the trees' effects and the bridge's
    matrices.
 5. (the_labelled_trees_representation_meets_the_closure_reading,
    two_pairs_of_the_four_shapes_have_a_composite_whose_parts_meet_the_closure_reading) For instruments of the four
    shapes, that representation meets the closure reading, so the composite's two parts do.
 6. (two_copies_of_the_one_world_side_by_side_have_a_composite_whose_parts_meet_the_closure_reading) For row 171's
    instruments, two copies of the one world at any two situations have such a composite: KTensor holds, each part is
    of rank two, and each part meets KSaturationClosure.
note: That two pairs never meet, and so run each on its own factor, is the Def's supplied reading, not a theorem
 here. The joint fragment's measurements are pairs of the two pairs' labelled trees; nothing here makes the two pairs
 meet, so nothing here says the joint fragment itself meets the closure reading on rank four. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoPairsSideBySideTheirJointFragmentPairsOfLabelledTreesEachRunOnItsOwnCarriersFactorAndTheCompositeOfTheTwoPairs
import Theorems.Thm_APFSib_two_ways_at_a_place_through_any_links_with_the_bridge_for_each_make_a_composite_whose_product_effects_and_states_are_kronecker_products_so_item_v_and_KTensor_hold
import Theorems.Thm_APFSib_a_composite_whose_product_effects_are_the_kronecker_products_of_its_two_parts_read_through_a_reindexing_has_a_composite_representation_whose_isometry_is_unitary
import Theorems.Thm_APFSib_the_one_worlds_clean_gadget_x_reading_quarter_word_and_weak_gadget_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_closure_reading_measurements_included

set_option autoImplicit false

open Matrix APFSib.Fragment APFSib.Measure APFSib.Steering

namespace APFSib.TwoPairs

theorem kron_mul (A B C D : M2) :
    APFTarget.kron A B * APFTarget.kron C D = APFTarget.kron (A * C) (B * D) := by
  ext p q
  simp only [Matrix.mul_apply, APFTarget.kron, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem kron_ct (A B : M2) : (APFTarget.kron A B)ᴴ = APFTarget.kron Aᴴ Bᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, APFTarget.kron, star_mul']

theorem kron_one_one : APFTarget.kron (1 : M2) (1 : M2) = 1 := by
  ext p q
  simp only [APFTarget.kron, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

theorem kron_zero_right (A : M2) : APFTarget.kron A (0 : M2) = 0 := by
  ext p q
  simp only [APFTarget.kron, Matrix.zero_apply, mul_zero]

theorem kron_zero_left (B : M2) : APFTarget.kron (0 : M2) B = 0 := by
  ext p q
  simp only [APFTarget.kron, Matrix.zero_apply, zero_mul]

/-- The form of a joint matrix on a joint vector after a joint matrix acts on it. -/
theorem form_mulVec (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (X : Fin 2 × Fin 2 → ℂ) :
    star (N *ᵥ X) ⬝ᵥ (M *ᵥ (N *ᵥ X)) = star X ⬝ᵥ ((Nᴴ * M * N) *ᵥ X) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Forms add over a finite sum of joint matrices. -/
theorem form_finsum {ι : Type} (u : Finset ι) (M : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (X : Fin 2 × Fin 2 → ℂ) : ∑ i ∈ u, star X ⬝ᵥ (M i *ᵥ X) = star X ⬝ᵥ ((∑ i ∈ u, M i) *ᵥ X) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]

theorem kron_sum_right {ι : Type} (u : Finset ι) (A : M2) (F : ι → M2) :
    APFTarget.kron A (∑ i ∈ u, F i) = ∑ i ∈ u, APFTarget.kron A (F i) := by
  ext p q
  simp only [APFTarget.kron, Matrix.sum_apply, Finset.mul_sum]

theorem kron_sum_left {ι : Type} (u : Finset ι) (B : M2) (F : ι → M2) :
    APFTarget.kron (∑ i ∈ u, F i) B = ∑ i ∈ u, APFTarget.kron (F i) B := by
  ext p q
  simp only [APFTarget.kron, Matrix.sum_apply, Finset.sum_mul]

/-- The form of the joint identity is the joint vector's squared length. -/
theorem form_one_re (X : Fin 2 × Fin 2 → ℂ) : (star X ⬝ᵥ ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *ᵥ X)).re =
    ∑ c, Complex.normSq (X c) := by
  rw [one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

section Pairs

variable {S1 S2 : Type} {A1 : S1 → Type} {A2 : S2 → Type} {sem1 : ∀ s, A1 s → Inst S1}
  {sem2 : ∀ s, A2 s → Inst S2}

/-- The weight a tree of the second pair gives a joint vector is the form of the identity beside its effect. -/
theorem weight2_eq : ∀ {s : S2} (t : Tree A2 sem2 s) (X : Fin 2 × Fin 2 → ℂ),
    weight2 t X = (star X ⬝ᵥ (APFTarget.kron 1 (eff t) *ᵥ X)).re := by
  intro s t
  induction t with
  | yes s =>
    intro X
    simp only [weight2, eff]
    rw [kron_one_one, form_one_re]
  | no s =>
    intro X
    simp only [weight2, eff]
    rw [kron_zero_right, zero_mulVec, dotProduct_zero, Complex.zero_re]
  | step s a child ih =>
    intro X
    simp only [weight2, eff, ih, onSecond, form_mulVec]
    rw [← Complex.re_sum, form_finsum, kron_sum_right]
    congr 3
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [kron_ct, kron_mul, kron_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The weight a pair of trees gives a joint vector is the form of the Kronecker product of their effects. -/
theorem weight12_eq {s2 : S2} (t2 : Tree A2 sem2 s2) : ∀ {s : S1} (t1 : Tree A1 sem1 s) (X : Fin 2 × Fin 2 → ℂ),
    weight12 t2 t1 X = (star X ⬝ᵥ (APFTarget.kron (eff t1) (eff t2) *ᵥ X)).re := by
  intro s t1
  induction t1 with
  | yes s =>
    intro X
    simp only [weight12, eff]
    exact weight2_eq t2 X
  | no s =>
    intro X
    simp only [weight12, eff]
    rw [kron_zero_left, zero_mulVec, dotProduct_zero, Complex.zero_re]
  | step s a child ih =>
    intro X
    simp only [weight12, eff, ih, onFirst, form_mulVec]
    rw [← Complex.re_sum, form_finsum, kron_sum_left]
    congr 3
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [kron_ct, kron_mul, kron_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem weight2_nonneg : ∀ {s : S2} (t : Tree A2 sem2 s) (X : Fin 2 × Fin 2 → ℂ), 0 ≤ weight2 t X := by
  intro s t
  induction t with
  | yes s => intro X; exact Finset.sum_nonneg (fun c _ => Complex.normSq_nonneg _)
  | no s => intro X; exact le_refl 0
  | step s a child ih => intro X; exact Finset.sum_nonneg (fun j _ => ih j _)

theorem weight12_nonneg {s2 : S2} (t2 : Tree A2 sem2 s2) :
    ∀ {s : S1} (t1 : Tree A1 sem1 s) (X : Fin 2 × Fin 2 → ℂ), 0 ≤ weight12 t2 t1 X := by
  intro s t1
  induction t1 with
  | yes s => intro X; exact weight2_nonneg t2 X
  | no s => intro X; exact le_refl 0
  | step s a child ih => intro X; exact Finset.sum_nonneg (fun j _ => ih j _)

open APFSib.JointBridge

/-- A form on the four corners in row, read back through the corners, is the form on pairs of sides. -/
theorem form_corners (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (v : Fin 4 → ℂ) :
    ∑ k, ∑ l, star (v k) * M (corners.symm k) (corners.symm l) * v l =
      star (fun c => v (corners c)) ⬝ᵥ (M *ᵥ (fun c => v (corners c))) := by
  rw [← Equiv.sum_comp corners]
  simp only [Equiv.symm_apply_apply, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Equiv.sum_comp corners]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ring

/-- One less a Kronecker product of two effects is the first's complement beside the second, and the identity
beside the second's complement. -/
theorem one_sub_kron (E1 E2 : M2) :
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - APFTarget.kron E1 E2 =
      APFTarget.kron (1 - E1) E2 + APFTarget.kron 1 (1 - E2) := by
  rw [← kron_one_one]
  ext p q
  simp only [APFTarget.kron, Matrix.sub_apply, Matrix.add_apply]
  ring

theorem one_corners (k l : Fin 4) :
    (1 : Matrix (Fin 4) (Fin 4) ℂ) k l = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (corners.symm k) (corners.symm l) := by
  simp only [Matrix.one_apply, corners.symm.injective.eq_iff]

/-- The matrix of a pair of trees is a positive contraction. -/
theorem pairEff_pos {s1 : S1} {s2 : S2} (t1 : Tree A1 sem1 s1) (t2 : Tree A2 sem2 s2) :
    APFTarget.PosContraction (Matrix.of fun k l =>
      APFTarget.kron (eff t1) (eff t2) (corners.symm k) (corners.symm l)) := by
  have hH1 := (APFSib.Join.posContraction_eff t1).1.1
  have hH2 := (APFSib.Join.posContraction_eff t2).1.1
  have hH : ∀ k l, APFTarget.kron (eff t1) (eff t2) (corners.symm l) (corners.symm k) =
      star (APFTarget.kron (eff t1) (eff t2) (corners.symm k) (corners.symm l)) := fun k l => by
    simp only [APFTarget.kron]
    rw [hH1, hH2, star_mul']
  refine ⟨⟨fun k l => by simp only [Matrix.of_apply]; exact hH k l, fun v => ?_⟩, ⟨fun k l => ?_, fun v => ?_⟩⟩
  · simp only [Matrix.of_apply]
    show 0 ≤ (∑ k, ∑ l, star (v k) * APFTarget.kron (eff t1) (eff t2) (corners.symm k) (corners.symm l) * v l).re
    rw [form_corners, ← weight12_eq]
    exact weight12_nonneg _ _ _
  · simp only [Matrix.sub_apply, Matrix.of_apply]
    show (1 : Matrix (Fin 4) (Fin 4) ℂ) l k - APFTarget.kron (eff t1) (eff t2) (corners.symm l) (corners.symm k) =
      star ((1 : Matrix (Fin 4) (Fin 4) ℂ) k l - APFTarget.kron (eff t1) (eff t2) (corners.symm k) (corners.symm l))
    rw [star_sub, hH, Matrix.one_apply, Matrix.one_apply]
    by_cases h : k = l
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  · simp only [Matrix.sub_apply, Matrix.of_apply]
    show 0 ≤ (∑ k, ∑ l, star (v k) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) k l -
      APFTarget.kron (eff t1) (eff t2) (corners.symm k) (corners.symm l)) * v l).re
    have e : ∀ k l, (1 : Matrix (Fin 4) (Fin 4) ℂ) k l - APFTarget.kron (eff t1) (eff t2) (corners.symm k)
        (corners.symm l) = ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - APFTarget.kron (eff t1) (eff t2))
          (corners.symm k) (corners.symm l) := fun k l => by
      rw [one_corners, Matrix.sub_apply]
    simp only [e]
    rw [form_corners, one_sub_kron, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have h1 : (1 : M2) - eff t1 = eff (compl t1) := (eff_compl t1).symm
    have h2 : (1 : M2) - eff t2 = eff (compl t2) := (eff_compl t2).symm
    have h3 : (1 : M2) = eff (Tree.yes (A := A1) (sem := sem1) s1) := rfl
    rw [h1, h2, ← weight12_eq, h3, ← weight12_eq]
    exact add_nonneg (weight12_nonneg _ _ _) (weight12_nonneg _ _ _)

/-- A pair of labelled trees' outcome matrices sum to one. -/
theorem pair_meas_sum {k1 k2 : ℕ} {s1 : S1} {s2 : S2} (t1 : LTree A1 sem1 k1 s1) (t2 : LTree A2 sem2 k2 s2) :
    ∑ o : Fin k1 × Fin k2, (Matrix.of fun k l => APFTarget.kron (eff (yesAt o.1 t1)) (eff (yesAt o.2 t2))
      (corners.symm k) (corners.symm l)) = 1 := by
  have h : ∑ o : Fin k1 × Fin k2, APFTarget.kron (eff (yesAt o.1 t1)) (eff (yesAt o.2 t2)) =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    have e1 := eff_yesAt_sum t1
    have e2 := eff_yesAt_sum t2
    calc ∑ o : Fin k1 × Fin k2, APFTarget.kron (eff (yesAt o.1 t1)) (eff (yesAt o.2 t2))
        = APFTarget.kron (∑ o, eff (yesAt o t1)) (∑ o, eff (yesAt o t2)) := ?_
      _ = 1 := by rw [e1, e2, kron_one_one]
    ext p q
    simp only [Matrix.sum_apply, APFTarget.kron, Fintype.sum_prod_type, Finset.sum_mul_sum]
  ext k l
  rw [one_corners, ← h]
  simp only [Matrix.sum_apply, Matrix.of_apply]

/-- The world's weight of a pair of trees on a mixture of joints is the real part of the trace of the joint's matrix
times the pair's. -/
theorem pair_weight_trace {s1 : S1} {s2 : S2} (σ : JMix) (x : Tree A1 sem1 s1 × Tree A2 sem2 s2) :
    pairWeight σ x = (APFTarget.tr (rhoJ σ * Matrix.of fun k l => APFTarget.kron (eff x.1) (eff x.2)
      (corners.symm k) (corners.symm l))).re := by
  set M := APFTarget.kron (eff x.1) (eff x.2) with hM
  have hf : ∀ i, ∑ k, ∑ l, jvec (σ.2.1 i).2 k * star (jvec (σ.2.1 i).2 l) * M (corners.symm l) (corners.symm k) =
      star (APFSib.Place.toC (σ.2.1 i).2) ⬝ᵥ (M *ᵥ APFSib.Place.toC (σ.2.1 i).2) := fun i => by
    rw [Finset.sum_comm]
    have h := form_corners M (jvec (σ.2.1 i).2)
    have hv : (fun c => jvec (σ.2.1 i).2 (corners c)) = APFSib.Place.toC (σ.2.1 i).2 := by
      funext c; simp only [jvec, Equiv.symm_apply_apply]
    rw [hv] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  unfold APFTarget.tr
  simp only [Matrix.mul_apply, rhoJ, Finset.sum_mul, Matrix.of_apply]
  rw [Finset.sum_comm]
  have sum3 : ∀ f : Fin 4 → Fin 4 → Fin σ.1 → ℂ, ∑ y, ∑ x, ∑ i, f y x i = ∑ i, ∑ x, ∑ y, f y x i := by
    intro f
    calc ∑ y, ∑ x, ∑ i, f y x i = ∑ y, ∑ i, ∑ x, f y x i :=
          Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
      _ = ∑ i, ∑ y, ∑ x, f y x i := Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, f y x i := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [sum3]
  have h4 : ∀ i, ∑ k, ∑ l, ((((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) : ℝ) : ℂ) *
      ketN (jvec (σ.2.1 i).2) k l * M (corners.symm l) (corners.symm k) =
      ((((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) : ℝ) : ℂ) *
        (star (APFSib.Place.toC (σ.2.1 i).2) ⬝ᵥ (M *ᵥ APFSib.Place.toC (σ.2.1 i).2)) := fun i => by
    rw [← hf i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [ketN]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h4 i), Complex.re_sum]
  unfold pairWeight
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_ofReal_mul, hM, ← weight12_eq]
  ring

/-- Two pairs side by side have a composite representation with a unitary isometry, whose parts are each pair's
representation of its labelled trees: the trees' effects and the bridge's matrices. -/
theorem two_pairs_have_a_composite_representation {s1 : S1} {s2 : S2} :
    ∃ C : APFTarget.CompositeRep (twoPairs A1 sem1 s1 A2 sem2 s2),
      C.RA =
        ({ n := 2, ρ := APFBridge.rhoOf, e := eff,
           effects_pos := fun t => APFSib.Join.posContraction_eff t,
           states_density := APFBridge.states_density,
           meas_sum := fun m => eff_yesAt_sum m.2,
           weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t } :
          APFTarget.SoundRep (ltreeFragment A1 sem1 s1)) ∧
      C.RB =
        ({ n := 2, ρ := APFBridge.rhoOf, e := eff,
           effects_pos := fun t => APFSib.Join.posContraction_eff t,
           states_density := APFBridge.states_density,
           meas_sum := fun m => eff_yesAt_sum m.2,
           weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t } :
          APFTarget.SoundRep (ltreeFragment A2 sem2 s2)) ∧
      APFTarget.KTensor C := by
  obtain ⟨C, hA, hB, -, hT⟩ := APFSib.Composite.composite_from_reindexed_kronecker (twoPairs A1 sem1 s1 A2 sem2 s2)
    
        ({ n := 2, ρ := APFBridge.rhoOf, e := eff,
           effects_pos := fun t => APFSib.Join.posContraction_eff t,
           states_density := APFBridge.states_density,
           meas_sum := fun m => eff_yesAt_sum m.2,
           weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t } :
          APFTarget.SoundRep (ltreeFragment A1 sem1 s1))
    
        ({ n := 2, ρ := APFBridge.rhoOf, e := eff,
           effects_pos := fun t => APFSib.Join.posContraction_eff t,
           states_density := APFBridge.states_density,
           meas_sum := fun m => eff_yesAt_sum m.2,
           weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t } :
          APFTarget.SoundRep (ltreeFragment A2 sem2 s2))
    { n := 4
      ρ := rhoJ
      e := fun x => Matrix.of fun k l => APFTarget.kron (eff x.1) (eff x.2) (corners.symm k) (corners.symm l)
      effects_pos := fun x => pairEff_pos x.1 x.2
      states_density := jstates_density
      meas_sum := fun m => pair_meas_sum m.1.2 m.2.2
      weight_trace := fun σ x => pair_weight_trace σ x }
    corners (fun _ _ _ _ => rfl)
  exact ⟨C, hA, hB, hT⟩

end Pairs

section Closure

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

open APFSib.Tuple

/-- For instruments of the four shapes, a pair's representation of its labelled trees meets the closure reading. -/
theorem the_labelled_trees_representation_meets_the_closure_reading
    (q : ℝ) (hq : 0 < q)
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
    (s0 : S) :
    APFTarget.KSaturationClosure 
        ({ n := 2, ρ := APFBridge.rhoOf, e := eff,
           effects_pos := fun t => APFSib.Join.posContraction_eff t,
           states_density := APFBridge.states_density,
           meas_sum := fun m => eff_yesAt_sum m.2,
           weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t } :
          APFTarget.SoundRep (ltreeFragment A sem s0)) := by
  refine ⟨?_, ?_, ?_⟩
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

/-- For instruments of the four shapes, two pairs side by side have a composite representation with a unitary
isometry, each of whose parts is that pair's representation of its labelled trees and meets the closure reading. -/
theorem two_pairs_of_the_four_shapes_have_a_composite_whose_parts_meet_the_closure_reading
    (q : ℝ) (hq : 0 < q)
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
    (s01 s02 : S) :
    ∃ C : APFTarget.CompositeRep (twoPairs A sem s01 A sem s02), APFTarget.KTensor C ∧ C.RA.n = 2 ∧ C.RB.n = 2 ∧
      APFTarget.KSaturationClosure C.RA ∧ APFTarget.KSaturationClosure C.RB := by
  obtain ⟨C, hA, hB, hK⟩ := two_pairs_have_a_composite_representation (A1 := A) (sem1 := sem) (A2 := A)
    (sem2 := sem) (s1 := s01) (s2 := s02)
  refine ⟨C, hK, by rw [hA], by rw [hB], ?_, ?_⟩
  · rw [hA]; exact the_labelled_trees_representation_meets_the_closure_reading q hq hT hR hQ hW s01
  · rw [hB]; exact the_labelled_trees_representation_meets_the_closure_reading q hq hT hR hQ hW s02

end Closure

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.WeakGadget
  APFBridge APFSib.Tuple APFSib.WorldClosure

/-- Two copies of the one world side by side, each a carrier with its own partner and the world's clean gadget,
x-reading, quarter word and weak gadget at every situation: at every pair of situations they have a composite
representation with a unitary isometry, each of whose parts is that copy's representation of its labelled trees and
meets the closure reading. -/
theorem two_copies_of_the_one_world_side_by_side_have_a_composite_whose_parts_meet_the_closure_reading :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s) ∧
      ∀ s01 s02 : Sit, ∃ C : APFTarget.CompositeRep (twoPairs (fun _ => Fin 4) sem s01 (fun _ => Fin 4) sem s02),
        APFTarget.KTensor C ∧ C.RA.n = 2 ∧ C.RB.n = 2 ∧ APFTarget.KSaturationClosure C.RA ∧
          APFTarget.KSaturationClosure C.RB := by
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
    fun s => (worldWeak_eq s).symm, fun s01 s02 => ?_⟩
  refine two_pairs_of_the_four_shapes_have_a_composite_whose_parts_meet_the_closure_reading (2 / 3) (by norm_num)
    ?_ ?_ ?_ ?_ s01 s02
  · intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB hfree
      (normSq_scale _ (gTotal_pos s))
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

end APFSib.TwoPairs
