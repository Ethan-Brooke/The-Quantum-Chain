/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_at_every_two_places_the_full_Choi_corner_is_tensor_faithful_and_a_map_of_one_way_is_completely_positive_exactly_when_its_Choi_matrix_is_positive
title: At every two places, the full Choi corner. The products of the two ways' units are the world's and are the joint's sixteen units, so the corner is full and tensor-faithful; a map of one way extends by the identity on the reference; its Choi matrix is what the extension makes of the corner's rank-one element and fixes the map; and the map is positive on the corner exactly when its Choi matrix is positive, exactly when it is a sum of conjugations, exactly when it is positive at every finite reference
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 20:54 Pacific: "Proceed as advised on the seven", of
 TEE_UP_calls_37_to_43 (call 42: the builder types the Choi corner at every two places and folds it in;
 RULING_calls_37_to_43, 2026-11-27). Paper 5 Supplement v7.33, lines 2448 to 2466 (the blockwise Choi criterion) and
 2722 to 2732 (the Choi-faithful same-type reference theorem), read in the staged copy. Paper 5's K5 (line 3092 to
 3093), clause 29 as split in Sib's round-1 page. Row 66 (pass 254): the first way's context word at p, run on the
 joint with a reference held at q, gives its own matrix. Sib's K2 and clause 8 files at a place (unit_eq,
 the_two_ways_maps_commute, the first way's map on the joint with a reference).
status: Theorems about the SUPPLIED world of record under the tube form and the maps of one way. Nothing is derived
 from the inputs. Families of three or more ways are not typed. The decomposition of a positive map as a sum of outer
 products is proved here from the weight form, by peeling one index at a time; no spectral theorem is used.
statement: in words.
 1. A positive map of any finite size is a sum of outer products of vectors, one for each index.
 2. The corner. The product of the first way's unit (a, b) and the second way's unit (c, d) is the joint's unit at
    (a, c), (b, d), and at every two places it is among what the world's actions generate. So every map of the
    joint is a sum of such products with its own entries, and the coefficients of such a sum are its entries: the
    corner is full and tensor-faithful. The two ways' maps commute.
 3. The corner's rank-one element, the outer product of the joint with a reference of the same type, is the sum of
    the matched products of units, and is positive.
 4. Local identity extension. A map of one way, extended by the identity on the reference, acts on a product as the
    map on the first way's factor and leaves the reference's factor as it was; the extension is linear; the
    identity extends to the identity.
 5. The Choi matrix is what the extension makes of the corner's rank-one element, and it fixes the map.
 6. The criterion. A map of one way is positive on the corner exactly when its Choi matrix is positive, exactly when
    it is a sum of four conjugations, exactly when it is positive at a reference of every finite type.
 7. The world's words. At every two places, the Choi matrix of the conjugation by the first way's context word at
    p is the outer product of what that word leaves on the joint with a reference held at q; such a map is positive
    at every reference.
 8. The transpose keeps every positive map of one way positive, but its Choi matrix reads minus two on the singlet,
    so it is neither positive on the corner nor a sum of conjugations: the corner tells it apart.
 9. The theorem of the file joins 2 to 8 at every two places.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Whether this is clause 29 as Paper 5
 states it is the author's reading. Nothing here says a weight, a state, a share or a ratio is a probability.
-/
import Definitions.Def_APFOne_TheChoiCornerPositiveMapsAMapOfOneWayExtendedByTheIdentityOnAReferenceItsChoiMatrixAConjugationTheTransposeKrausFormAndPositivityAtAReference
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false
open APFPaper6.TurnRule3 Matrix Complex APFSib.Place APFOne.TubeForm APFOne.TubeJoint

namespace APFOne.Choi

/-! A. A positive map is a sum of outer products. -/

theorem herm_apply {ι : Type} {M : Matrix ι ι ℂ} (h : Mᴴ = M) (i j : ι) : star (M j i) = M i j := by
  have := congrFun (congrFun h i) j
  simpa [conjTranspose_apply] using this

theorem diag_im {ι : Type} {M : Matrix ι ι ℂ} (h : Mᴴ = M) (i : ι) : (M i i).im = 0 := by
  have h1 := herm_apply h i i
  have h2 : (star (M i i)).im = (M i i).im := by rw [h1]
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

theorem star_single' {ι : Type} [DecidableEq ι] (i : ι) (a : ℂ) :
    star (Pi.single i a : ι → ℂ) = Pi.single i (star a) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem form_single {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i : ι) (a : ℂ) :
    star (Pi.single i a) ⬝ᵥ (M *ᵥ Pi.single i a) = star a * M i i * a := by
  rw [star_single']
  simp [dotProduct, mulVec, Pi.single_apply, mul_assoc]

theorem diag_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (h : IsPosOn M) (i : ι) :
    0 ≤ (M i i).re := by
  have := h.2 (Pi.single i 1)
  rwa [form_single, star_one, one_mul, mul_one] at this

theorem form_two {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i j : ι) (hij : i ≠ j) (a : ℂ) :
    star (Pi.single i a + Pi.single j (1 : ℂ) : ι → ℂ) ⬝ᵥ (M *ᵥ (Pi.single i a + Pi.single j (1 : ℂ))) =
      star a * M i i * a + star a * M i j + M j i * a + M j j := by
  have hs : star (Pi.single i a + Pi.single j (1 : ℂ) : ι → ℂ) = Pi.single i (star a) + Pi.single j 1 := by
    funext k
    by_cases h1 : k = i
    · subst h1; simp [hij]
    · by_cases h2 : k = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hs]
  simp [dotProduct, mulVec, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

theorem a_positive_matrix_with_nought_on_the_diagonal_has_nought_on_that_row {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (h : IsPosOn M) (i : ι)
    (h0 : M i i = 0) (j : ι) : M i j = 0 := by
  by_cases hij : i = j
  · subst hij; exact h0
  by_contra hz
  have hn : 0 < Complex.normSq (M i j) := Complex.normSq_pos.2 hz
  have hjj := diag_re_nonneg h j
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * Complex.normSq (M i j) = (M j j).re + 1 :=
    ⟨((M j j).re + 1) / Complex.normSq (M i j), by field_simp⟩
  have key := h.2 (Pi.single i (-(r : ℂ) * M i j) + Pi.single j (1 : ℂ))
  rw [form_two M i j hij, h0, ← herm_apply h.1 j i] at key
  have e : (star (-(r : ℂ) * M i j) * 0 * (-(r : ℂ) * M i j) + star (-(r : ℂ) * M i j) * M i j +
      star (M i j) * (-(r : ℂ) * M i j) + M j j).re = -2 * (r * Complex.normSq (M i j)) + (M j j).re := by
    simp only [mul_zero, zero_mul, zero_add, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.mul_im]
    ring
  rw [e, hr] at key
  linarith

theorem col_form {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (h : Mᴴ = M) (x : ι → ℂ) (i : ι) :
    star x ⬝ᵥ (fun j => M j i) = star ((M *ᵥ x) i) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [herm_apply h k i, mul_comm]


theorem diag_ofReal {ι : Type} {M : Matrix ι ι ℂ} (h : Mᴴ = M) (i : ι) : M i i = ((M i i).re : ℂ) :=
  Complex.ext (by simp) (by simp [diag_im h i])

theorem the_peeled_outer_product_entry {ι : Type} {M : Matrix ι ι ℂ} (h : Mᴴ = M) (i : ι) (hm : 0 < (M i i).re) (j k : ι) :
    vecMulVec (peelVec M i) (star (peelVec M i)) j k = M j i * M i k / ((M i i).re : ℂ) := by
  simp only [vecMulVec_apply, peelVec, Pi.star_apply, star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, herm_apply h i k, div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]

theorem single_mulVec_col {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i : ι) (t : ℂ) :
    M *ᵥ Pi.single i t = fun j => M j i * t := by
  funext j
  simp [mulVec, dotProduct_single]

theorem form_col {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (h : Mᴴ = M) (x : ι → ℂ) (i : ι) (t : ℂ) :
    star x ⬝ᵥ (fun j => M j i * t) = star ((M *ᵥ x) i) * t := by
  rw [← col_form h x i]
  simp only [dotProduct, Finset.sum_mul, mul_assoc]

theorem peeling_one_index_off_a_positive_matrix_leaves_it_positive_with_that_row_nought {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (h : IsPosOn M) (i : ι)
    (hm : 0 < (M i i).re) :
    IsPosOn (M - vecMulVec (peelVec M i) (star (peelVec M i))) ∧
      (∀ j, (M - vecMulVec (peelVec M i) (star (peelVec M i))) i j = 0) ∧
      ∀ k, (∀ j, M k j = 0) → ∀ j, (M - vecMulVec (peelVec M i) (star (peelVec M i))) k j = 0 := by
  have hE := the_peeled_outer_product_entry h.1 i hm
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (M i i).re = r := ⟨_, rfl⟩
  have hmi : M i i = (r : ℂ) := by rw [← hr]; exact diag_ofReal h.1 i
  simp only [hr] at hE hm
  have hm0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  refine ⟨⟨?_, fun u => ?_⟩, fun j => ?_, fun k hk j => ?_⟩
  · have hss : star (star (peelVec M i)) = peelVec M i := by
      funext k
      simp
    rw [conjTranspose_sub, conjTranspose_vecMulVec, hss, h.1]
  · have hV : vecMulVec (peelVec M i) (star (peelVec M i)) *ᵥ u = fun j => M j i * ((M *ᵥ u) i / r) := by
      funext j
      simp only [mulVec, dotProduct, hE]
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hA : star u ⬝ᵥ (vecMulVec (peelVec M i) (star (peelVec M i)) *ᵥ u) =
        star ((M *ᵥ u) i) * ((M *ᵥ u) i / r) := by
      rw [hV, form_col h.1]
    have hw : star (u - Pi.single i ((M *ᵥ u) i / r)) = star u - Pi.single i (star ((M *ᵥ u) i / r)) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have hB : star (u - Pi.single i ((M *ᵥ u) i / r)) ⬝ᵥ (M *ᵥ (u - Pi.single i ((M *ᵥ u) i / r))) =
        star u ⬝ᵥ (M *ᵥ u) - star ((M *ᵥ u) i) * ((M *ᵥ u) i / r) -
          star ((M *ᵥ u) i / r) * (M *ᵥ u) i + star ((M *ᵥ u) i / r) * (r * ((M *ᵥ u) i / r)) := by
      rw [hw, mulVec_sub, single_mulVec_col, sub_dotProduct, dotProduct_sub, dotProduct_sub, form_col h.1,
        single_dotProduct, single_dotProduct]
      simp only [hmi]
      ring
    have hs : star ((M *ᵥ u) i / r) = star ((M *ᵥ u) i) / r := by
      rw [star_div₀]
      congr 1
      exact Complex.conj_ofReal r
    have hkey : star u ⬝ᵥ ((M - vecMulVec (peelVec M i) (star (peelVec M i))) *ᵥ u) =
        star (u - Pi.single i ((M *ᵥ u) i / r)) ⬝ᵥ (M *ᵥ (u - Pi.single i ((M *ᵥ u) i / r))) := by
      rw [sub_mulVec, dotProduct_sub, hA, hB, hs]
      field_simp
      ring
    rw [hkey]
    exact h.2 _
  · rw [sub_apply, hE, hmi]
    field_simp
    ring
  · rw [sub_apply, hE, hk j, hk i]
    simp

theorem every_positive_matrix_is_a_sum_of_outer_products {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (h : IsPosOn M) :
    ∃ v : ι → ι → ℂ, M = ∑ k, vecMulVec (v k) (star (v k)) := by
  have key : ∀ s : Finset ι, ∃ v : ι → ι → ℂ,
      IsPosOn (M - ∑ k ∈ s, vecMulVec (v k) (star (v k))) ∧
      ∀ k ∈ s, ∀ j, (M - ∑ k ∈ s, vecMulVec (v k) (star (v k))) k j = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0, by simpa using h, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨v, hpos, hzero⟩ := ih
      have hsum : ∀ w : ι → ℂ, M - ∑ k ∈ insert i s, vecMulVec (Function.update v i w k)
          (star (Function.update v i w k)) =
          (M - ∑ k ∈ s, vecMulVec (v k) (star (v k))) - vecMulVec w (star w) := by
        intro w
        rw [Finset.sum_insert hi, Function.update_self, sub_add_eq_sub_sub_swap]
        congr 2
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (by rintro rfl; exact hi hk)]
      by_cases hp : 0 < ((M - ∑ k ∈ s, vecMulVec (v k) (star (v k))) i i).re
      · obtain ⟨h1, h2, h3⟩ := peeling_one_index_off_a_positive_matrix_leaves_it_positive_with_that_row_nought hpos i hp
        refine ⟨Function.update v i (peelVec (M - ∑ k ∈ s, vecMulVec (v k) (star (v k))) i), ?_, ?_⟩
        · rw [hsum]; exact h1
        · intro k hk j
          rw [hsum]
          rcases Finset.mem_insert.1 hk with rfl | hk'
          · exact h2 j
          · exact h3 k (hzero k hk') j
      · have hii : (M - ∑ k ∈ s, vecMulVec (v k) (star (v k))) i i = 0 :=
          Complex.ext (le_antisymm (not_lt.1 hp) (diag_re_nonneg hpos i)) (diag_im hpos.1 i)
        refine ⟨Function.update v i 0, ?_, ?_⟩
        · rw [hsum]; simpa using hpos
        · intro k hk j
          rw [hsum]
          rcases Finset.mem_insert.1 hk with rfl | hk'
          · simpa using a_positive_matrix_with_nought_on_the_diagonal_has_nought_on_that_row hpos k hii j
          · simpa using hzero k hk' j
  obtain ⟨v, -, hzero⟩ := key Finset.univ
  refine ⟨v, ?_⟩
  have h0 : M - ∑ k, vecMulVec (v k) (star (v k)) = 0 := by
    ext k j
    exact hzero k (Finset.mem_univ k) j
  exact sub_eq_zero.1 h0


/-! B. The Choi corner. -/

theorem kron (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    firstM A * secondM B = Matrix.of fun i j => A i.1 j.1 * B i.2 j.2 := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [firstM, secondM, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp [mul_ite, ite_mul]

theorem omega_apply (i : Ix) : toC APFPaper6.TwoWays.choiJoint i = (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 i.2 := by
  have h := a_map_of_the_first_way_on_the_joint_with_a_reference_is_its_own_matrix 1 i.1 i.2
  rw [firstM_one, one_mulVec] at h
  exact h

theorem isPos_vecMulVec {ι : Type} [Fintype ι] (v : ι → ℂ) : IsPosOn (vecMulVec v (star v)) := by
  refine ⟨?_, fun u => ?_⟩
  · have hss : star (star v) = v := by funext k; simp
    rw [conjTranspose_vecMulVec, hss]
  · have e : vecMulVec v (star v) *ᵥ u = fun j => v j * (star v ⬝ᵥ u) := by
      funext j
      simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Pi.star_apply, mul_assoc]
    have e2 : star u ⬝ᵥ (fun j => v j * (star v ⬝ᵥ u)) = star (star v ⬝ᵥ u) * (star v ⬝ᵥ u) := by
      rw [← star_dotProduct]
      simp only [dotProduct, Finset.sum_mul, mul_assoc]
    rw [e, e2]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (star v ⬝ᵥ u).re, sq_nonneg (star v ⬝ᵥ u).im]

theorem isPos_conj {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (hM : IsPosOn M) (B : Matrix ι ι ℂ) :
    IsPosOn (B * M * Bᴴ) := by
  refine ⟨?_, fun u => ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.1, Matrix.mul_assoc]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have e : star u ᵥ* B = star (Bᴴ *ᵥ u) := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [e]
    exact hM.2 _

theorem isPos_sum {ι κ : Type} [Fintype ι] (s : Finset κ) (M : κ → Matrix ι ι ℂ) (h : ∀ k ∈ s, IsPosOn (M k)) :
    IsPosOn (∑ k ∈ s, M k) := by
  refine ⟨?_, fun u => ?_⟩
  · rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun k hk => (h k hk).1
  · rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun k hk => (h k hk).2 u

theorem phi_expand (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Φ X = ∑ a : Fin 2, ∑ b : Fin 2, X a b • Φ (single a b 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show single a b (X a b) = X a b • single a b (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], map_smul]

theorem phi_from_choi (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Φ X = Matrix.of fun a b => ∑ c : Fin 2, ∑ d : Fin 2, X c d * choiM Φ (a, c) (b, d) := by
  rw [phi_expand Φ X]
  ext a b
  simp [Matrix.sum_apply, choiM]

theorem a_map_of_one_way_is_fixed_by_its_Choi_matrix (Φ Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    choiM Φ = choiM Ψ ↔ Φ = Ψ := by
  refine ⟨fun h => LinearMap.ext fun X => ?_, fun h => h ▸ rfl⟩
  rw [phi_from_choi Φ, phi_from_choi Ψ, h]

theorem the_extension_acts_on_a_product_by_the_map_on_the_first_way_and_the_identity_on_the_reference (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    extOn (Fin 2) Φ (firstM A * secondM B) = firstM (Φ A) * secondM B := by
  rw [kron, kron, phi_expand Φ A]
  ext ⟨x, c⟩ ⟨y, d⟩
  simp only [extOn, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem the_extension_applied_to_the_corners_rank_one_element_is_the_Choi_matrix (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    extOn (Fin 2) Φ (vecMulVec (toC APFPaper6.TwoWays.choiJoint) (star (toC APFPaper6.TwoWays.choiJoint))) =
      choiM Φ := by
  ext ⟨x, c⟩ ⟨y, d⟩
  simp only [extOn, choiM, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, omega_apply]
  fin_cases c <;> fin_cases d <;> simp [Matrix.one_apply]

theorem ext_id (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) :
    extOn κ LinearMap.id M = M := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [extOn, Matrix.of_apply, LinearMap.id_apply, single_apply]
  simp [Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> simp

theorem ext_add (κ : Type) (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (M N : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (c : ℂ) :
    extOn κ Φ (M + N) = extOn κ Φ M + extOn κ Φ N ∧ extOn κ Φ (c • M) = c • extOn κ Φ M := by
  constructor
  · ext i j
    simp only [extOn, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  · ext i j
    simp only [extOn, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem conj_single_apply (W : Matrix (Fin 2) (Fin 2) ℂ) (a b x y : Fin 2) :
    (W * single a b (1 : ℂ) * Wᴴ : Matrix (Fin 2) (Fin 2) ℂ) x y = W x a * star (W y b) := by
  simp [Matrix.mul_apply, single_apply, conjTranspose_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

theorem ext_conj (κ : Type) [Fintype κ] [DecidableEq κ] (W : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) :
    extOn κ (conjL W) M = firstOn κ W * M * (firstOn κ W)ᴴ := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [extOn, Matrix.of_apply]
  simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk, conj_single_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, firstOn, conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  simp [mul_ite, ite_mul, Fin.sum_univ_two, apply_ite (starRingEnd ℂ), Finset.sum_add_distrib, Finset.sum_ite_eq]
  ring

theorem ext_of_kraus (κ : Type) [Fintype κ] [DecidableEq κ] (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (W : Ix → Matrix (Fin 2) (Fin 2) ℂ) (hW : ∀ X, Φ X = ∑ k, W k * X * (W k)ᴴ)
    (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) :
    extOn κ Φ M = ∑ k, firstOn κ (W k) * M * (firstOn κ (W k))ᴴ := by
  simp only [← ext_conj]
  ext i j
  simp only [extOn, Matrix.of_apply, Matrix.sum_apply, hW, conjL, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm

theorem a_map_of_Kraus_form_is_positive_at_every_reference (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : KrausForm Φ) (κ : Type) [Fintype κ] [DecidableEq κ] : PosAtReference κ Φ := by
  obtain ⟨W, hW⟩ := h
  intro M hM
  rw [ext_of_kraus κ Φ W hW M]
  exact isPos_sum _ _ fun k _ => isPos_conj hM _

theorem corner_choi (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (h : CornerPositive Φ) :
    IsPosOn (choiM Φ) := by
  rw [← the_extension_applied_to_the_corners_rank_one_element_is_the_Choi_matrix]
  exact h _ (isPos_vecMulVec _)

theorem choi_kraus (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (h : IsPosOn (choiM Φ)) :
    KrausForm Φ := by
  obtain ⟨v, hv⟩ := every_positive_matrix_is_a_sum_of_outer_products h
  refine ⟨fun k => Matrix.of fun a c => v k (a, c), fun X => ?_⟩
  rw [phi_from_choi Φ X, hv]
  ext a b
  simp only [Matrix.of_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine ((Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring))

theorem a_map_of_one_way_is_positive_on_the_corner_exactly_when_its_Choi_matrix_is_positive_exactly_when_it_has_Kraus_form_exactly_when_it_is_positive_at_every_reference (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    (CornerPositive Φ ↔ IsPosOn (choiM Φ)) ∧ (IsPosOn (choiM Φ) ↔ KrausForm Φ) ∧
      (KrausForm Φ ↔ ∀ (κ : Type) [Fintype κ] [DecidableEq κ], PosAtReference κ Φ) := by
  have h1 : CornerPositive Φ → IsPosOn (choiM Φ) := corner_choi Φ
  have h2 : IsPosOn (choiM Φ) → KrausForm Φ := choi_kraus Φ
  have h3 : KrausForm Φ → ∀ (κ : Type) [Fintype κ] [DecidableEq κ], PosAtReference κ Φ :=
    fun h κ _ _ => a_map_of_Kraus_form_is_positive_at_every_reference Φ h κ
  have h4 : (∀ (κ : Type) [Fintype κ] [DecidableEq κ], PosAtReference κ Φ) → CornerPositive Φ :=
    fun h => h (Fin 2)
  exact ⟨⟨h1, fun h => h4 (h3 (h2 h))⟩, ⟨h2, fun h => h1 (h4 (h3 h))⟩, ⟨h3, fun h => h2 (h1 (h4 h))⟩⟩

theorem the_Choi_matrix_of_a_conjugation_is_the_outer_product_of_what_it_leaves_on_the_joint_with_a_reference (W : Matrix (Fin 2) (Fin 2) ℂ) :
    choiM (conjL W) = vecMulVec (firstM W *ᵥ toC APFPaper6.TwoWays.choiJoint)
      (star (firstM W *ᵥ toC APFPaper6.TwoWays.choiJoint)) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [choiM, Matrix.of_apply, vecMulVec_apply, Pi.star_apply,
    a_map_of_the_first_way_on_the_joint_with_a_reference_is_its_own_matrix]
  exact conj_single_apply W c d a b

theorem a_conjugation_is_positive_at_every_reference (W : Matrix (Fin 2) (Fin 2) ℂ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    PosAtReference κ (conjL W) := by
  intro M hM
  rw [ext_conj]
  exact isPos_conj hM _

theorem the_transpose_keeps_a_positive_map_of_one_way_positive {ι : Type} [Fintype ι] {X : Matrix ι ι ℂ} (h : IsPosOn X) : IsPosOn Xᵀ := by
  refine ⟨?_, fun u => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, transpose_apply]
    exact herm_apply h.1 j i
  · have e : star u ⬝ᵥ (Xᵀ *ᵥ u) = star (star u) ⬝ᵥ (X *ᵥ star u) := by
      simp only [dotProduct, mulVec, transpose_apply, Pi.star_apply, star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact h.2 _

theorem the_transposes_Choi_matrix_reads_minus_two_on_the_singlet :
    wform (toC APFPaper6.TwoWays.singlet) (choiM transL *ᵥ toC APFPaper6.TwoWays.singlet) = -2 := by
  simp [wform, choiM, transL, toC, APFPaper6.TwoWays.singlet, cpart, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, single_apply]
  norm_num

theorem the_transpose_is_neither_positive_on_the_corner_nor_of_Kraus_form : ¬ CornerPositive transL ∧ ¬ KrausForm transL := by
  have hn : ¬ IsPosOn (choiM transL) := fun h => by
    have := h.2 (toC APFPaper6.TwoWays.singlet)
    have e := the_transposes_Choi_matrix_reads_minus_two_on_the_singlet
    rw [wform] at e
    linarith
  exact ⟨fun h => hn (corner_choi _ h), fun h => hn ((a_map_of_one_way_is_positive_on_the_corner_exactly_when_its_Choi_matrix_is_positive_exactly_when_it_has_Kraus_form_exactly_when_it_is_positive_at_every_reference transL).2.1.2 h)⟩

theorem every_map_of_the_joint_is_a_sum_of_products_of_the_two_ways_units_with_its_own_entries (M : Matrix Ix Ix ℂ) :
    M = ∑ i : Ix, ∑ j : Ix, M i j • (firstM (single i.1 j.1 1) * secondM (single i.2 j.2 1)) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← unit_eq, smul_single, smul_eq_mul, mul_one]

theorem a_sum_of_products_of_the_two_ways_units_has_its_coefficients_as_entries (m : Ix → Ix → ℂ) (k l : Ix) :
    (∑ i : Ix, ∑ j : Ix, m i j • (firstM (single i.1 j.1 1) * secondM (single i.2 j.2 1))) k l = m k l := by
  simp only [← unit_eq, smul_single, smul_eq_mul, mul_one]
  have h := congrFun (congrFun (matrix_eq_sum_single (Matrix.of m)) k) l
  simpa using h.symm

theorem the_corners_rank_one_element_is_the_sum_of_the_matched_products_of_units :
    vecMulVec (toC APFPaper6.TwoWays.choiJoint) (star (toC APFPaper6.TwoWays.choiJoint)) =
      ∑ c : Fin 2, ∑ d : Fin 2, firstM (single c d 1) * secondM (single c d 1) := by
  simp only [kron]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [vecMulVec_apply, Pi.star_apply, omega_apply, Matrix.sum_apply, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_two, single_apply]

theorem at_every_two_places_the_full_Choi_corner_is_tensor_faithful_and_a_map_of_one_way_is_completely_positive_exactly_when_its_Choi_matrix_is_positive (p q : V3) :
    (∀ a b c d : Fin 2,
        firstM (single a b (1 : ℂ)) * secondM (single c d 1) ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q) ∧
          firstM (single a b (1 : ℂ)) * secondM (single c d 1) = single (a, c) (b, d) 1) ∧
      (∀ M : Matrix Ix Ix ℂ,
        M = ∑ i : Ix, ∑ j : Ix, M i j • (firstM (single i.1 j.1 1) * secondM (single i.2 j.2 1))) ∧
      (∀ (m : Ix → Ix → ℂ) (k l : Ix),
        (∑ i : Ix, ∑ j : Ix, m i j • (firstM (single i.1 j.1 1) * secondM (single i.2 j.2 1))) k l = m k l) ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, Commute (firstM A) (secondM B)) ∧
      (vecMulVec (toC APFPaper6.TwoWays.choiJoint) (star (toC APFPaper6.TwoWays.choiJoint)) =
          ∑ c : Fin 2, ∑ d : Fin 2, firstM (single c d 1) * secondM (single c d 1) ∧
        IsPosOn (vecMulVec (toC APFPaper6.TwoWays.choiJoint) (star (toC APFPaper6.TwoWays.choiJoint)))) ∧
      (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, extOn (Fin 2) Φ (firstM A * secondM B) = firstM (Φ A) * secondM B) ∧
        (∀ (M N : Matrix Ix Ix ℂ) (c : ℂ),
          extOn (Fin 2) Φ (M + N) = extOn (Fin 2) Φ M + extOn (Fin 2) Φ N ∧
            extOn (Fin 2) Φ (c • M) = c • extOn (Fin 2) Φ M) ∧
        extOn (Fin 2) Φ (vecMulVec (toC APFPaper6.TwoWays.choiJoint) (star (toC APFPaper6.TwoWays.choiJoint))) =
          choiM Φ ∧
        (∀ Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, choiM Φ = choiM Ψ ↔ Φ = Ψ) ∧
        ((CornerPositive Φ ↔ IsPosOn (choiM Φ)) ∧ (IsPosOn (choiM Φ) ↔ KrausForm Φ) ∧
          (KrausForm Φ ↔ ∀ (κ : Type) [Fintype κ] [DecidableEq κ], PosAtReference κ Φ))) ∧
      (∀ M : Matrix Ix Ix ℂ, extOn (Fin 2) LinearMap.id M = M) ∧
      (∀ c : Fin 4,
        choiM (conjL (ctxMatAt p c)) =
          vecMulVec (toC (runSecond tubeFormLinks (wordsAt q 0) (runFirst tubeFormLinks (wordsAt p c)
            (APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.choiJoint)) p q))
            (star (toC (runSecond tubeFormLinks (wordsAt q 0) (runFirst tubeFormLinks (wordsAt p c)
              (APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.choiJoint)) p q))) ∧
        ∀ (κ : Type) [Fintype κ] [DecidableEq κ], PosAtReference κ (conjL (ctxMatAt p c))) ∧
      ((∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosOn X → IsPosOn (transL X)) ∧
        wform (toC APFPaper6.TwoWays.singlet) (choiM transL *ᵥ toC APFPaper6.TwoWays.singlet) = -2 ∧
        ¬ CornerPositive transL ∧ ¬ KrausForm transL) :=
  ⟨fun a b c d => ⟨Subalgebra.mul_mem _ (APFOne.TwoPlaces.first_unit_mem2 p q a b)
      (APFOne.TwoPlaces.second_unit_mem2 p q c d), (unit_eq (a, c) (b, d)).symm⟩,
    every_map_of_the_joint_is_a_sum_of_products_of_the_two_ways_units_with_its_own_entries, a_sum_of_products_of_the_two_ways_units_has_its_coefficients_as_entries, the_two_ways_maps_commute, ⟨the_corners_rank_one_element_is_the_sum_of_the_matched_products_of_units, isPos_vecMulVec _⟩,
    fun Φ => ⟨the_extension_acts_on_a_product_by_the_map_on_the_first_way_and_the_identity_on_the_reference Φ, ext_add (Fin 2) Φ, the_extension_applied_to_the_corners_rank_one_element_is_the_Choi_matrix Φ, fun Ψ => a_map_of_one_way_is_fixed_by_its_Choi_matrix Φ Ψ, a_map_of_one_way_is_positive_on_the_corner_exactly_when_its_Choi_matrix_is_positive_exactly_when_it_has_Kraus_form_exactly_when_it_is_positive_at_every_reference Φ⟩,
    ext_id (Fin 2),
    fun c => ⟨by
        rw [(APFOne.TwoPlaces.a_first_ways_context_at_one_place_is_fixed_by_what_it_does_to_the_joint_with_a_reference_at_another
          p q c).1]
        exact the_Choi_matrix_of_a_conjugation_is_the_outer_product_of_what_it_leaves_on_the_joint_with_a_reference _,
      fun κ _ _ => a_conjugation_is_positive_at_every_reference _ κ⟩,
    ⟨fun _ h => the_transpose_keeps_a_positive_map_of_one_way_positive h, the_transposes_Choi_matrix_reads_minus_two_on_the_singlet, the_transpose_is_neither_positive_on_the_corner_nor_of_Kraus_form⟩⟩

end APFOne.Choi
