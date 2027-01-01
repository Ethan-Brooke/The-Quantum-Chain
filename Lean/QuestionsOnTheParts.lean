/-
Paper 5, Theorem 7(b), the last part of Theorem 8, and Proposition C.

1. Questions on the two parts, asked together, settle the chances of every question on the pair.
2. A result that is selected, and not the only one, has a chance of at most one exactly when its branches make up no more than one.
3. The division of an answer into pieces, which Assumption 4 speaks of, can be had with a second system in a fixed state. The pieces are the answers to a question on the second system.
-/
import ASureAnswer
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace PaperFive

/-! ## 1. Questions on the parts -/

section parts
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

/-- **Questions on the parts settle the chances of the pair.** Let the operations of two systems go with one another, and let the products of one from each span those of the pair. Two real additive rules that take
the same value at an operation and at its adjoint, and that agree on every product of two operations each of which is its own adjoint, agree on everything -/
theorem questions_settle (A D : StarSubalgebra ℂ R) (go : ∀ a ∈ A, ∀ d ∈ D, a * d = d * a) (all : Submodule.span ℂ {r : R | ∃ a ∈ A, ∃ d ∈ D, r = a * d} = ⊤) (p q : R →ₗ[ℝ] ℝ)
    (hp : ∀ r, p (star r) = p r) (hq : ∀ r, q (star r) = q r) (h : ∀ a ∈ A, star a = a → ∀ d ∈ D, star d = d → p (a * d) = q (a * d)) : p = q := by
  -- an operation is one that is its own adjoint, plus `i` times another
  have parts : ∀ S : StarSubalgebra ℂ R, ∀ a ∈ S, ∃ u ∈ S, ∃ v ∈ S, star u = u ∧ star v = v ∧ a = u + I • v := fun S a ha => by
    have hs := star_mem ha
    refine ⟨(1 / 2 : ℂ) • (a + star a), S.smul_mem (add_mem ha hs) _, (-I / 2) • (a - star a), S.smul_mem (sub_mem ha hs) _, ?_, ?_, ?_⟩
    · rw [star_smul, star_add, star_star, add_comm]; congr 1; simp
    · rw [star_smul, star_sub, star_star, ← neg_sub a, smul_neg, ← neg_smul]; congr 1; simp; ring
    · rw [smul_smul, show I * (-I / 2) = 1 / 2 by rw [mul_div_assoc', mul_neg, I_mul_I, neg_neg]]; module
  have turned : ∀ a ∈ A, star a = a → ∀ d ∈ D, star d = d → p (I • (a * d)) = 0 ∧ q (I • (a * d)) = 0 := fun a ha sa d hd sd => by
    have e : star (I • (a * d)) = -(I • (a * d)) := by rw [star_smul, star_mul, sa, sd, ← go a ha d hd]; simp
    have p1 := hp (I • (a * d)); have q1 := hq (I • (a * d))
    rw [e, map_neg] at p1 q1
    constructor <;> linarith
  have prod : ∀ a ∈ A, ∀ d ∈ D, p (a * d) = q (a * d) ∧ p (I • (a * d)) = q (I • (a * d)) := fun a ha d hd => by
    obtain ⟨u, hu, v, hv, su, sv, rfl⟩ := parts A a ha
    obtain ⟨x, hx, y, hy, sx, sy, rfl⟩ := parts D d hd
    have e1 : (u + I • v) * (x + I • y) = u * x - v * y + (I • (u * y) + I • (v * x)) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_smul_comm, I_mul_I, mul_smul_comm, neg_smul, one_smul]; abel
    have e2 : I • ((u + I • v) * (x + I • y)) = I • (u * x) - I • (v * y) - (u * y + v * x) := by
      rw [e1, smul_add, smul_sub, smul_add, smul_smul, smul_smul, I_mul_I, neg_smul, neg_smul, one_smul, one_smul]; abel
    have t1 := turned u hu su y hy sy; have t2 := turned v hv sv x hx sx; have t3 := turned u hu su x hx sx; have t4 := turned v hv sv y hy sy
    rw [e2, e1]
    simp only [map_add, map_sub, h u hu su x hx sx, h v hv sv y hy sy, h u hu su y hy sy, h v hv sv x hx sx, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
    exact ⟨trivial, trivial⟩
  ext r
  have hr : r ∈ Submodule.span ℂ {r : R | ∃ a ∈ A, ∃ d ∈ D, r = a * d} := by rw [all]; trivial
  have both : p r = q r ∧ p (I • r) = q (I • r) := by
    induction hr using Submodule.span_induction with
    | mem x hx => obtain ⟨a, ha, d, hd, rfl⟩ := hx; exact prod a ha d hd
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, map_add, map_add, map_add, map_add, hx.1, hy.1, hx.2, hy.2]; exact ⟨rfl, rfl⟩
    | smul z x _ hx =>
      have s : ∀ y : R, z • y = z.re • y + z.im • (I • y) := fun y => by
        conv_lhs => rw [← re_add_im z]
        rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      have c : I • (z • x) = z.re • (I • x) - z.im • x := by
        rw [smul_comm, s, smul_smul I I, I_mul_I, neg_smul, one_smul, smul_neg, sub_eq_add_neg]
      have t : ∀ (f : R →ₗ[ℝ] ℝ) (a : ℝ) (y : R), f (a • y) = a * f y := fun f a y => by rw [LinearMap.map_smul, smul_eq_mul]
      rw [c, s x]; simp only [map_add, map_sub, t, hx.1, hx.2]; exact ⟨trivial, trivial⟩
  exact both.1

end parts

/-! ## 2. A selected result -/

/-- **No chance above one.** The branches `K` of a selected result give at most the whole for every state exactly when the sum of `K† K` is at most one -/
theorem no_more_than_the_whole {n m : ℕ} {κ : Type*} [Fintype κ] (K : κ → Matrix (Fin m) (Fin n) ℂ) :
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef → (∑ z, K z * X * (K z)ᴴ).trace.re ≤ X.trace.re) ↔ (1 - ∑ z, (K z)ᴴ * K z).PosSemidef := by
  set S := ∑ z, (K z)ᴴ * K z with hS
  have e : ∀ X : Matrix (Fin n) (Fin n) ℂ, X.trace - (∑ z, K z * X * (K z)ᴴ).trace = ((1 - S) * X).trace := fun X => by
    rw [sub_mul, one_mul, trace_sub, hS, trace_sum, Finset.sum_mul, trace_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by rw [trace_mul_comm, ← Matrix.mul_assoc]
  have herm : (1 - S).IsHermitian := by
    refine isHermitian_one.sub ?_
    rw [hS, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  constructor
  · intro h
    refine .of_dotProduct_mulVec_nonneg herm fun v => ?_
    have t : ((1 - S) * vecMulVec v (star v)).trace = star v ⬝ᵥ ((1 - S) *ᵥ v) := by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    have a := h _ (posSemidef_vecMulVec_self_star v)
    have b : 0 ≤ (star v ⬝ᵥ ((1 - S) *ᵥ v)).re := by rw [← t, ← e, sub_re]; linarith
    have c : (star v ⬝ᵥ ((1 - S) *ᵥ v)).im = 0 := herm.im_star_dotProduct_mulVec_self v
    exact Complex.nonneg_iff.2 ⟨b, c.symm⟩
  · intro h X hX
    have : 0 ≤ ((1 - S) * X).trace := by
      obtain ⟨Y, rfl⟩ := a_root hX
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
      exact (h.mul_mul_conjTranspose_same Y).trace_nonneg
    rw [← e] at this
    have := (Complex.nonneg_iff.1 this).1
    rw [sub_re] at this; linarith

/-! ## 3. A division, with a second system -/

/-- **Any division can be had with a second system.** Let `f` be the fixed state of a second system with `D` places, and let `c` be amplitudes for the pieces, with the squares adding to one. Then there is a question on the
second system, given by an orthonormal basis `g`, whose answer `k` has the amplitude `c k`. So an answer with the amplitude `a` is divided into pieces with the amplitudes `a * c k`, by a question on the second system alone -/
theorem any_division {D : ℕ} (f c : EuclideanSpace ℂ (Fin D)) (hf : ‖f‖ = 1) (hc : ‖c‖ = 1) : ∃ g : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)), ∀ k, inner ℂ (g k) f = c k := by
  have pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with q | q
    · subst q; rw [Subsingleton.elim f 0, norm_zero] at hf; exact absurd hf zero_ne_one
    · exact q
  let o : Fin D := ⟨0, pos⟩
  have ext : ∀ v : EuclideanSpace ℂ (Fin D), ‖v‖ = 1 → ∃ b : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)), b o = v := fun v hv => by
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin D)) (ι := Fin D) (by simp) (v := fun _ => v) (s := {o})
      ⟨fun _ => hv, fun i j ij => absurd (Subtype.ext (i.2.trans j.2.symm)) ij⟩
    exact ⟨b, hb o rfl⟩
  obtain ⟨u, hu⟩ := ext f hf
  obtain ⟨v, hv⟩ := ext c hc
  let U := u.equiv v (Equiv.refl _)
  have Uf : U f = c := by rw [← hu, ← hv]; simp [U]
  refine ⟨(EuclideanSpace.basisFun (Fin D) ℂ).map U.symm, fun k => ?_⟩
  rw [OrthonormalBasis.map_apply, ← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, Uf, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp

end PaperFive

#print axioms PaperFive.questions_settle
#print axioms PaperFive.no_more_than_the_whole
#print axioms PaperFive.any_division
