/-
name: APFSib_one_reference_of_the_members_own_size_decides_whether_a_map_is_positive_beside_every_reference_and_the_mirror_passes_alone_and_fails_beside_one
title: One reference of the member's own size decides whether a map is positive beside every reference, and the mirror passes alone and fails beside one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K5 on the rebuilt occupant, Closet 092e29669, 22 December 2026, on the author's word to him of 14:51, "Yes, let's close K5 next.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A context of k times n held rings: a reference member of k rings beside a member of n rings, as in row 4273.
 1. the_extension_leaves_the_reference, the_extension_is_the_only_one: a map of the member has just one extension that leaves the reference as it is.
 2. the_corner_is_faithful_and_full: with a reference of the same size, different maps are told apart there, and every joint readout is what some map makes.
 3. one_same_type_reference_is_enough: positive beside every reference, positive beside one of the same size, the one corner matrix positive, and a sum of
    conjugations are one condition.
 4. one_joint_preparation_decides: one family of preparations of the n times n context tests any map.
 5. the_mirror_fails_beside_a_reference: transposing the member's states keeps each positive and keeps the trace, and with n at least 2 fails beside a
    reference of the same size.
note: The clauses are those of Paper 5, Supplement v7.33, lines 3063 to 3065. The reference is the other member of one context, and no second occupant. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFSib_AMapOfAMemberExtendedBesideAReferenceItsCornerMatrixAndWhatItIsToBePositiveBesideEveryReference
import Theorems.Thm_APFSib_K4_on_the_rebuilt_occupant_its_four_clauses_together_for_two_members_of_one_context_of_held_rings_read_against_ring_0

set_option autoImplicit false

namespace APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open scoped TensorProduct ComplexOrder

variable {k n : ℕ}

theorem withReference_apply (Φ : Maps n) (Z : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (i i' : Fin k) (a b : Fin n) :
    withReference k Φ Z (ringAt (i, a)) (ringAt (i', b)) = Φ (blockAt Z i i') a b := by
  show Φ (blockAt Z (ringAt.symm (ringAt (i, a))).1 (ringAt.symm (ringAt (i', b))).1) _ _ = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem entry_by_entry {Z Z' : Matrix (Fin (k * n)) (Fin (k * n)) ℂ}
    (h : ∀ i a i' b, Z (ringAt (i, a)) (ringAt (i', b)) = Z' (ringAt (i, a)) (ringAt (i', b))) : Z = Z' := by
  ext r s
  obtain ⟨⟨i, a⟩, rfl⟩ := ringAt.surjective r
  obtain ⟨⟨i', b⟩, rfl⟩ := ringAt.surjective s
  exact h i a i' b

/-- **1. Local identity extension.** On a product the extension leaves the reference's part as it is and does the map to
the member's part. -/
theorem the_extension_leaves_the_reference (Φ : Maps n) (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    withReference k Φ (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (Φ Y) := by
  refine entry_by_entry fun i a i' b => ?_
  have : blockAt (inFirst n X * inSecond k Y) i i' = X i i' • Y := by
    ext a b; rw [both_together]; simp [blockAt, -finProdFinEquiv_apply_val, kroneckerMap_apply]
  rw [withReference_apply, this, map_smul, both_together]
  simp [-finProdFinEquiv_apply_val, kroneckerMap_apply]

/-- **2. It is the only one.** Any map of the joint readouts that does so on products is the extension. -/
theorem the_extension_is_the_only_one (Φ : Maps n) (Ψ : Maps (k * n))
    (h : ∀ X Y, Ψ (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (Φ Y)) : Ψ = withReference k Φ := by
  obtain ⟨F, hF⟩ := the_composite_is_the_tensor_product (m := k) (n := n)
  refine LinearMap.ext fun Z => ?_
  obtain ⟨t, rfl⟩ := F.surjective Z
  induction t with
  | zero => simp
  | tmul X Y => rw [hF, h, the_extension_leaves_the_reference]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem conjBy_apply (K X : Matrix (Fin n) (Fin n) ℂ) : conjBy K X = K * X * Kᴴ := rfl

/-- A conjugation, extended, is the conjugation by the member's matrix among the context's. -/
theorem a_conjugation_extended (K : Matrix (Fin n) (Fin n) ℂ) : conjBy (inSecond k K) = withReference k (conjBy K) := by
  refine the_extension_is_the_only_one _ _ fun X Y => ?_
  have c := (clause_25_they_commute (n := n) X K).eq
  rw [conjBy_apply, conjBy_apply, map_mul, map_mul, ← star_eq_conjTranspose K, map_star, star_eq_conjTranspose, ← mul_assoc, ← c,
    mul_assoc, mul_assoc, mul_assoc]

theorem withReference_add (Φ Ψ : Maps n) : withReference k (Φ + Ψ) = withReference k Φ + withReference k Ψ := by
  refine (the_extension_is_the_only_one _ _ fun X Y => ?_).symm
  rw [LinearMap.add_apply, LinearMap.add_apply, the_extension_leaves_the_reference, the_extension_leaves_the_reference, map_add, mul_add]

theorem withReference_smul (c : ℂ) (Φ : Maps n) : withReference k (c • Φ) = c • withReference k Φ := by
  refine (the_extension_is_the_only_one _ _ fun X Y => ?_).symm
  rw [LinearMap.smul_apply, LinearMap.smul_apply, the_extension_leaves_the_reference, map_smul, mul_smul_comm]

theorem withReference_zero : withReference k (0 : Maps n) = 0 := by
  have := withReference_smul (k := k) (0 : ℂ) (0 : Maps n); simpa using this

theorem choi_apply (Φ : Maps n) (i a i' b : Fin n) : choi Φ (ringAt (i, a)) (ringAt (i', b)) = Φ (single i i' 1) a b := by
  rw [choi, withReference_apply]
  have e : blockAt (vecMulVec (same n) (star (same n))) i i' = single i i' (1 : ℂ) := ?_
  · rw [e]
  ext x y
  simp only [blockAt, same, of_apply, vecMulVec_apply, Pi.star_apply, Equiv.symm_apply_apply, single_apply]
  by_cases h : i = x <;> by_cases h' : i' = y <;> simp [h, h']

/-- **3. The corner is faithful and full.** Different maps are told apart there, and every joint readout of the corner is
what some map makes. -/
theorem the_corner_is_faithful_and_full : Function.Injective (choi (n := n)) ∧ Function.Surjective (choi (n := n)) := by
  constructor
  · intro Φ Ψ h
    refine Matrix.ext_linearMap _ fun i i' => LinearMap.ext_ring (Matrix.ext fun a b => ?_)
    have := congrFun (congrFun h (ringAt (i, a))) (ringAt (i', b))
    rw [choi_apply, choi_apply] at this
    exact this
  · intro Z
    let Φ : Maps n := {
      toFun := fun X => of fun a b => ∑ i, ∑ i', X i i' * Z (ringAt (i, a)) (ringAt (i', b))
      map_add' := fun X Y => by ext a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by ext a b; simp [mul_assoc, Finset.mul_sum] }
    refine ⟨Φ, entry_by_entry fun i a i' b => ?_⟩
    rw [choi_apply]
    show ∑ x, ∑ y, single i i' (1 : ℂ) x y * Z (ringAt (x, a)) (ringAt (y, b)) = _
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i']
    · simp
    · intro y _ h; simp [Ne.symm h]
    · simp
    · intro x _ h; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm h]
    · simp

theorem a_sum_of_conjugations_is_completely_positive (Φ : Maps n) (h : IsSumOfConjugations Φ) : CompletelyPositive Φ := by
  obtain ⟨r, K, rfl⟩ := h
  intro k Z hZ
  have e : ∀ s : Finset (Fin r), withReference k (∑ α ∈ s, conjBy (K α)) = ∑ α ∈ s, conjBy (inSecond k (K α)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [withReference_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, withReference_add, ih, a_conjugation_extended]
  rw [e, LinearMap.sum_apply]
  exact posSemidef_sum _ fun α _ => hZ.mul_mul_conjTranspose_same _

/-- A positive matrix is a finite sum of outer products. -/
theorem a_positive_matrix_is_a_sum_of_outer_products {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (h : M.PosSemidef) :
    ∃ v : Fin N → Fin N → ℂ, M = ∑ α, vecMulVec (v α) (star (v α)) := by
  have ev : ∀ α, 0 ≤ h.1.eigenvalues α := fun α => by
    rw [h.1.eigenvalues_eq]; exact (Complex.le_def.1 (h.dotProduct_mulVec_nonneg _)).1
  refine ⟨fun α r => (Real.sqrt (h.1.eigenvalues α) : ℂ) * (h.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r α, ?_⟩
  conv_lhs => rw [h.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext r s
  rw [mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have q : (Real.sqrt (h.1.eigenvalues α) : ℂ) * (Real.sqrt (h.1.eigenvalues α) : ℂ) = (h.1.eigenvalues α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ev α)]
  rw [mul_diagonal, vecMulVec_apply, Pi.star_apply, star_mul', star_apply]
  simp only [Complex.star_def, Complex.conj_ofReal, Function.comp_apply]
  rw [show ((RCLike.ofReal (h.1.eigenvalues α) : ℂ)) = (h.1.eigenvalues α : ℂ) from rfl, ← q]
  ring

/-- **4. One reference of the member's own size is enough.** For a map of the member's readouts these are one condition:
positive with every reference; positive with a reference of the same size; the one matrix read off the corner positive; a
sum of conjugations. -/
theorem one_same_type_reference_is_enough (Φ : Maps n) :
    (CompletelyPositive Φ ↔ KeepsPositive (withReference n Φ)) ∧ (KeepsPositive (withReference n Φ) ↔ (choi Φ).PosSemidef) ∧
      ((choi Φ).PosSemidef ↔ IsSumOfConjugations Φ) := by
  have cd : (choi Φ).PosSemidef → IsSumOfConjugations Φ := by
    intro h
    obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products h
    refine ⟨n * n, fun α => of fun a i => v α (ringAt (i, a)), ?_⟩
    refine (the_corner_is_faithful_and_full (n := n)).1 (entry_by_entry fun i a i' b => ?_)
    rw [hv, choi_apply, LinearMap.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [conjBy_apply, vecMulVec_apply, mul_apply, Finset.sum_eq_single i']
    · rw [mul_apply, Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · intro y _ hy
      rw [mul_apply, Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy], zero_mul]
    · simp
  have bc : KeepsPositive (withReference n Φ) → (choi Φ).PosSemidef := fun h => h _ (posSemidef_vecMulVec_self_star _)
  have da := a_sum_of_conjugations_is_completely_positive Φ
  exact ⟨⟨fun h => h n, fun h => da (cd (bc h))⟩, ⟨bc, fun h => da (cd h) n⟩, ⟨cd, fun h => bc (da h n)⟩⟩

/-- **5. One joint preparation decides.** The context of `n * n` rings has a family of preparations such that any map of the
member's readouts is completely positive exactly when, the reference left as it is, it keeps that one family's state
positive. -/
theorem one_joint_preparation_decides (hn : 1 ≤ n) : ∃ D : Prep (n * n), ∀ Φ : Maps n,
    (withReference n Φ (density D)).PosSemidef ↔ CompletelyPositive Φ := by
  obtain ⟨P, hP⟩ := every_doubled_number_is_a_familys (n := n * n) fun r => if (ringAt.symm r).1 = (ringAt.symm r).2 then 1 else 0
  have num : famNum P = (2 : ℂ) • same n := by
    rw [hP]; funext r
    by_cases h : (ringAt.symm r).1 = (ringAt.symm r).2
    · simp only [Pi.smul_apply, same, if_pos h, smul_eq_mul]; simp
    · simp only [Pi.smul_apply, same, if_neg h, smul_eq_mul]; simp
  have ne : famNum P ≠ 0 := by
    intro h
    have := congrFun h (ringAt (⟨0, hn⟩, ⟨0, hn⟩))
    rw [num, Pi.smul_apply, same, Equiv.symm_apply_apply] at this
    simp at this
  refine ⟨⟨P, ne⟩, fun Φ => ?_⟩
  have pos := size_pos ⟨P, ne⟩
  obtain ⟨c, hc, e⟩ : ∃ c : ℝ, 0 < c ∧ density ⟨P, ne⟩ = (c : ℂ) • vecMulVec (same n) (star (same n)) := by
    refine ⟨(twoEnded (famNum P) (famNum P) 1)⁻¹ * 4, mul_pos (inv_pos.2 pos) (by norm_num), ?_⟩
    rw [density, num, ← num, Complex.coe_smul, mul_smul]
    congr 1
    rw [num, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
    rw [← Complex.coe_smul (4 : ℝ)]
    norm_num
  rw [e, map_smul, Complex.coe_smul, ((one_same_type_reference_is_enough Φ).1).trans (one_same_type_reference_is_enough Φ).2.1]
  constructor
  · intro h
    have := h.smul (inv_nonneg.2 hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  · intro h; exact PosSemidef.smul h hc.le

/-- **6. The mirror passes alone and fails beside a reference.** Reading every number of a member the other way round
transposes its states. That keeps each of the member's own states positive, and its whole. With two rings or more it is not
completely positive: beside a same-type reference the one joint preparation catches it. -/
theorem the_mirror_fails_beside_a_reference (hn : 2 ≤ n) :
    (∀ P : Prep n, (density P).map (starRingEnd ℂ) = transposed n (density P)) ∧ KeepsPositive (transposed n) ∧
      (∀ X, (transposed n X).trace = X.trace) ∧ ¬CompletelyPositive (transposed n) := by
  refine ⟨fun P => ?_, fun Z hZ => hZ.transpose, fun X => trace_transpose X, fun h => ?_⟩
  · have := (density_facts P).1.1
    ext a b
    have e := congrFun (congrFun this b) a
    rw [conjTranspose_apply] at e
    exact e
  · have p := ((one_same_type_reference_is_enough (transposed n)).2.1).1 (h n)
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have ne : i0 ≠ i1 := by simp [i0, i1]
    let v : Fin (n * n) → ℂ := Pi.single (ringAt (i0, i1)) 1 - Pi.single (ringAt (i1, i0)) 1
    have q := p.dotProduct_mulVec_nonneg v
    have val : star v ⬝ᵥ (choi (transposed n) *ᵥ v) = -2 := by
      have sv : star v = Pi.single (ringAt (i0, i1)) 1 - Pi.single (ringAt (i1, i0)) 1 := by
        simp only [v, star_sub, ← Pi.single_star, star_one]
      rw [sv, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      simp only [single_dotProduct, mulVec_single_one, col_apply, one_mul, choi_apply]
      simp [transposed, ne, ne.symm]
      norm_num
    rw [val] at q
    have := (Complex.le_def.1 q).1
    norm_num at this

end APFSib.K5OnTheOccupant
