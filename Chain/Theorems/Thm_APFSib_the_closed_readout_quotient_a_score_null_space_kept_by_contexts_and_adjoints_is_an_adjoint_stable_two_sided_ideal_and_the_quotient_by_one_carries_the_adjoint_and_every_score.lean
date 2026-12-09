/-
APFSib.ReadoutQuotient. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 23:12 Pacific, "Proceed - let's get as far on k2 as we can on this pass".

Source: Paper 5 Supplement v7.33, lines 792 to 893: the score null space, "context saturated" and "adjoint
saturated" score families, the lemma "Context-orbit annihilator", the lemma "Contextual null versus score
null", and the theorem "Canonical closed-readout quotient". The Paper 1 missions on Prove2Me (Proved,
September) already hold the null ideal of equivalent-word differences and the quotient with its unique
factorization of multiplicative maps. What they do not hold is the adjoint. This file adds it.

What is here, for ANY real algebra with an adjoint.
1. (Context-orbit annihilator.) Take any family of scores, that is, linear functionals. Suppose it is
   context saturated: each score read through any left and right context agrees with some combination of
   the scores. Suppose it is adjoint saturated: each score read through the adjoint agrees with some
   combination of the scores. Then the elements every score reads as nought form a two-sided ideal stable
   under the adjoint. If some score reads the unit as one, the unit is not in it.
2. (Contextual null inside score null.) If equivalent elements have the same value under every score,
   every combination of differences of equivalent elements is read as nought by every score.
3. The two null spaces are equal exactly when the scores separate the classes: any two elements with the
   same value under every score differ by a combination of differences of equivalent elements. On
   representatives this is close to a restatement.
4. (The quotient carries the adjoint.) For any two-sided ideal stable under the adjoint, the quotient has
   an operation that sends the class of x to the class of the adjoint of x. It is its own inverse, turns
   products round, keeps sums, the unit and real multiples.
5. The quotient map is onto and its kernel is the ideal.
6. Every score that is nought on the ideal factors through the quotient in exactly one way.
7. (Self-adjoint representatives, lines 915 to 930.) A class that the adjoint keeps has a representative
   that the adjoint keeps: half the sum of any representative and its adjoint.

What is not here. The norm, and the quotient as a real C*-algebra (the Supplement's corollary at 895).
That the adjoint on the quotient is unique among quotients with the same kernel. The join to the Paper 1
missions' own definitions (their word model and null ideal): this file is on any algebra with an adjoint
and any ideal, so it applies to theirs once theirs is given an adjoint. Whether a fragment's scores are
context saturated and adjoint saturated: here those are hypotheses.

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Real.Star

set_option autoImplicit false

namespace APFSib.ReadoutQuotient

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- A combination of scores reads as nought whatever every score reads as nought. -/
theorem a_combination_of_scores_is_nought_where_every_score_is (Sig : Set (A →ₗ[ℝ] ℝ))
    (τ : A →ₗ[ℝ] ℝ) (hτ : τ ∈ Submodule.span ℝ Sig) (x : A) (hx : ∀ σ ∈ Sig, σ x = 0) : τ x = 0 := by
  induction hτ using Submodule.span_induction with
  | mem σ hσ => exact hx σ hσ
  | zero => rfl
  | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]

/-- 1. The context-orbit annihilator. -/
theorem the_score_null_space_of_a_context_and_adjoint_saturated_family_is_an_adjoint_stable_two_sided_ideal
    [StarRing A] (Sig : Set (A →ₗ[ℝ] ℝ))
    (hctx : ∀ σ ∈ Sig, ∀ L R : A, ∃ τ ∈ Submodule.span ℝ Sig, ∀ X : A, τ X = σ (L * X * R))
    (hadj : ∀ σ ∈ Sig, ∃ τ ∈ Submodule.span ℝ Sig, ∀ X : A, τ X = σ (star X)) :
    ∃ N : Ideal A, N.IsTwoSided ∧ (∀ x : A, x ∈ N ↔ ∀ σ ∈ Sig, σ x = 0) ∧ (∀ x ∈ N, star x ∈ N) ∧
      ((∃ σ ∈ Sig, σ 1 = 1) → (1 : A) ∉ N) := by
  let N : Ideal A :=
    { carrier := {x | ∀ σ ∈ Sig, σ x = 0}
      add_mem' := fun {a b} ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ, add_zero]
      zero_mem' := fun σ _ => map_zero σ
      smul_mem' := fun c x hx σ hσ => by
        obtain ⟨τ, hτ, hτe⟩ := hctx σ hσ c 1
        have h := a_combination_of_scores_is_nought_where_every_score_is Sig τ hτ x hx
        rw [hτe, mul_one] at h
        exact h }
  refine ⟨N, ⟨fun {a} b ha σ hσ => ?_⟩, fun x => Iff.rfl, fun x hx σ hσ => ?_, ?_⟩
  · obtain ⟨τ, hτ, hτe⟩ := hctx σ hσ 1 b
    have h := a_combination_of_scores_is_nought_where_every_score_is Sig τ hτ a ha
    rw [hτe, one_mul] at h
    exact h
  · obtain ⟨τ, hτ, hτe⟩ := hadj σ hσ
    have h := a_combination_of_scores_is_nought_where_every_score_is Sig τ hτ x hx
    rw [hτe] at h
    exact h
  · rintro ⟨σ, hσ, h1⟩ hmem
    have h0 : σ 1 = 0 := hmem σ hσ
    rw [h1] at h0
    exact one_ne_zero h0

/-- 2. Contextual null inside score null. -/
theorem every_combination_of_differences_of_equivalent_elements_is_score_null
    (Sig : Set (A →ₗ[ℝ] ℝ)) (rel : A → A → Prop)
    (hrel : ∀ a b : A, rel a b → ∀ σ ∈ Sig, σ a = σ b) :
    ∀ x ∈ Submodule.span ℝ {d : A | ∃ a b : A, rel a b ∧ d = a - b}, ∀ σ ∈ Sig, σ x = 0 := by
  intro x hx σ hσ
  induction hx using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨a, b, hab, rfl⟩ := hd
    rw [map_sub, hrel a b hab σ hσ, sub_self]
  | zero => exact map_zero σ
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- 3. The two null spaces are equal exactly when the scores separate the classes. -/
theorem the_two_null_spaces_are_equal_exactly_when_the_scores_separate_the_classes
    (Sig : Set (A →ₗ[ℝ] ℝ)) (rel : A → A → Prop) :
    (∀ x : A, (∀ σ ∈ Sig, σ x = 0) →
        x ∈ Submodule.span ℝ {d : A | ∃ a b : A, rel a b ∧ d = a - b}) ↔
      (∀ x y : A, (∀ σ ∈ Sig, σ x = σ y) →
        x - y ∈ Submodule.span ℝ {d : A | ∃ a b : A, rel a b ∧ d = a - b}) := by
  constructor
  · intro h x y hxy
    exact h (x - y) fun σ hσ => by rw [map_sub, hxy σ hσ, sub_self]
  · intro h x hx
    have h0 := h x 0 fun σ hσ => by rw [hx σ hσ, map_zero]
    rwa [sub_zero] at h0

/-- 4. The quotient by a two-sided ideal stable under the adjoint carries the adjoint. -/
theorem the_quotient_by_an_adjoint_stable_two_sided_ideal_carries_the_adjoint
    [StarRing A] [StarModule ℝ A] (I : Ideal A) [I.IsTwoSided] (hI : ∀ x ∈ I, star x ∈ I) :
    ∃ s : A ⧸ I → A ⧸ I,
      (∀ x : A, s (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (star x)) ∧
      (∀ a : A ⧸ I, s (s a) = a) ∧
      (∀ a b : A ⧸ I, s (a * b) = s b * s a) ∧
      (∀ a b : A ⧸ I, s (a + b) = s a + s b) ∧
      s 1 = 1 ∧
      (∀ (r : ℝ) (a : A ⧸ I), s (r • a) = r • s a) := by
  let f : A →+* (A ⧸ I)ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (Ideal.Quotient.mk I (star x))
      map_one' := by rw [star_one, map_one, MulOpposite.op_one]
      map_mul' := fun x y => by rw [star_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by rw [star_zero, map_zero, MulOpposite.op_zero]
      map_add' := fun x y => by rw [star_add, map_add, MulOpposite.op_add] }
  have hf : ∀ a ∈ I, f a = 0 := by
    intro a ha
    show MulOpposite.op (Ideal.Quotient.mk I (star a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI a ha), MulOpposite.op_zero]
  let g : A ⧸ I →+* (A ⧸ I)ᵐᵒᵖ := Ideal.Quotient.lift I f hf
  have hg : ∀ x : A, (g (Ideal.Quotient.mk I x)).unop = Ideal.Quotient.mk I (star x) := by
    intro x
    show (Ideal.Quotient.lift I f hf (Ideal.Quotient.mk I x)).unop = _
    rw [Ideal.Quotient.lift_mk]
    rfl
  refine ⟨fun a => (g a).unop, hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    show (g (g (Ideal.Quotient.mk I x)).unop).unop = _
    rw [hg, hg, star_star]
  · intro a b
    show (g (a * b)).unop = (g b).unop * (g a).unop
    rw [map_mul, MulOpposite.unop_mul]
  · intro a b
    show (g (a + b)).unop = (g a).unop + (g b).unop
    rw [map_add, MulOpposite.unop_add]
  · show (g 1).unop = 1
    rw [map_one, MulOpposite.unop_one]
  · intro r a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : r • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (r • x) :=
      (map_smul (Ideal.Quotient.mkₐ ℝ I) r x).symm
    show (g (r • Ideal.Quotient.mk I x)).unop = r • (g (Ideal.Quotient.mk I x)).unop
    rw [h1, hg, hg, star_smul, star_trivial]
    exact map_smul (Ideal.Quotient.mkₐ ℝ I) r (star x)

omit [Algebra ℝ A] in
/-- 5. The quotient map is onto and its kernel is the ideal. -/
theorem the_quotient_map_is_onto_and_its_kernel_is_the_ideal (I : Ideal A) [I.IsTwoSided] :
    Function.Surjective (Ideal.Quotient.mk I) ∧ ∀ x : A, Ideal.Quotient.mk I x = 0 ↔ x ∈ I :=
  ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

/-- 6. Every score that is nought on the ideal factors through the quotient in exactly one way. -/
theorem every_score_that_is_nought_on_the_ideal_factors_through_the_quotient_in_one_way
    (I : Ideal A) [I.IsTwoSided] (σ : A →ₗ[ℝ] ℝ) (h : ∀ x ∈ I, σ x = 0) :
    ∃! σ' : (A ⧸ I) →ₗ[ℝ] ℝ, ∀ x : A, σ' (Ideal.Quotient.mk I x) = σ x := by
  have hπ : Function.Surjective (Ideal.Quotient.mkₐ ℝ I).toLinearMap :=
    Ideal.Quotient.mkₐ_surjective ℝ I
  have hπx : ∀ x : A, (Ideal.Quotient.mkₐ ℝ I).toLinearMap x = Ideal.Quotient.mk I x := fun _ => rfl
  have hk : LinearMap.ker (Ideal.Quotient.mkₐ ℝ I).toLinearMap ≤ LinearMap.ker σ := by
    intro x hx
    rw [LinearMap.mem_ker, hπx] at hx
    rw [LinearMap.mem_ker]
    exact h x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have key : ∀ x : A, ((Ideal.Quotient.mkₐ ℝ I).toLinearMap.quotKerEquivOfSurjective hπ).symm
      (Ideal.Quotient.mk I x) = Submodule.Quotient.mk x := by
    intro x
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk, hπx]
  refine ⟨((LinearMap.ker (Ideal.Quotient.mkₐ ℝ I).toLinearMap).liftQ σ hk).comp
    ((Ideal.Quotient.mkₐ ℝ I).toLinearMap.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_, ?_⟩
  · intro x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, key, Submodule.liftQ_apply]
  · intro τ hτ
    refine LinearMap.ext fun a => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, key, Submodule.liftQ_apply, hτ x]

/-- 7. A class that the adjoint keeps has a representative that the adjoint keeps. -/
theorem every_class_the_adjoint_keeps_has_a_representative_the_adjoint_keeps
    [StarRing A] [StarModule ℝ A] (I : Ideal A) [I.IsTwoSided] (X : A)
    (h : Ideal.Quotient.mk I (star X) = Ideal.Quotient.mk I X) :
    ∃ H : A, star H = H ∧ Ideal.Quotient.mk I H = Ideal.Quotient.mk I X := by
  refine ⟨(1 / 2 : ℝ) • (X + star X), ?_, ?_⟩
  · rw [star_smul, star_trivial, star_add, star_star, add_comm]
  · have h1 : Ideal.Quotient.mk I ((1 / 2 : ℝ) • (X + star X)) =
        (1 / 2 : ℝ) • Ideal.Quotient.mk I (X + star X) := map_smul (Ideal.Quotient.mkₐ ℝ I) _ _
    rw [h1, map_add, h, ← two_smul ℝ (Ideal.Quotient.mk I X), smul_smul]
    norm_num

end APFSib.ReadoutQuotient
