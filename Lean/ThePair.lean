/-
Paper 5, Theorem 7. Two systems, whose operations go with one another and share the quarter turn. If the first is a full matrix system, the operations of the pair are
the matrices over the operations of the second, in one way only. This is the tensor product. Nothing done to one is noticed at the other, and the products
settle all chances. And for two questions on either side the square of the Bell expression is four less the product of the commutators.
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

open Matrix

namespace PaperFive

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] R) (D : Subalgebra ℂ R)

/-- the operation of the first that takes the place `j` to the place `i` -/
noncomputable def unit' (i j : Fin m) : R := φ (single i j 1)

theorem unit_mul (i j k l : Fin m) : unit' φ i j * unit' φ k l = if j = k then unit' φ i l else 0 := by
  unfold unit'
  rw [← map_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]

theorem unit_sum : ∑ i, unit' φ i i = 1 := by
  unfold unit'
  rw [← map_sum, ← map_one φ]; congr 1
  ext a b; simp [Matrix.sum_apply, single_apply, Matrix.one_apply, Finset.sum_ite_eq, ite_and, eq_comm]

/-- the operation of the pair with the entries `b` -/
noncomputable def together (b : Matrix (Fin m) (Fin m) D) : R := ∑ i, ∑ j, unit' φ i j * (b i j : R)

variable {φ D}

/-- the entries are read off again -/
theorem entry (go : ∀ (x : Matrix (Fin m) (Fin m) ℂ), ∀ d ∈ D, φ x * d = d * φ x) (b : Matrix (Fin m) (Fin m) D) (i j : Fin m) :
    ∑ k, unit' φ k i * together φ D b * unit' φ j k = b i j := by
  have gU : ∀ (p q : Fin m) (d : D), unit' φ p q * (d : R) = d * unit' φ p q := fun p q d => go _ _ d.2
  have one : ∀ k, unit' φ k i * together φ D b * unit' φ j k = unit' φ k k * (b i j : R) := fun k => by
    unfold together
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [← mul_assoc, unit_mul, if_pos rfl, mul_assoc, ← gU, ← mul_assoc, unit_mul, if_pos rfl]
      · intro l _ hl
        rw [← mul_assoc, unit_mul, if_pos rfl, mul_assoc, ← gU, ← mul_assoc, unit_mul, if_neg hl, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro l _ hl
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← mul_assoc, unit_mul, if_neg (Ne.symm hl), zero_mul, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun k _ => one k, ← Finset.sum_mul, unit_sum, one_mul]

theorem in_one_way (go : ∀ (x : Matrix (Fin m) (Fin m) ℂ), ∀ d ∈ D, φ x * d = d * φ x) : Function.Injective (together φ D) := fun b c h => by
  ext i j; rw [← entry go b i j, ← entry go c i j, h]

theorem together_mul (go : ∀ (x : Matrix (Fin m) (Fin m) ℂ), ∀ d ∈ D, φ x * d = d * φ x) (b c : Matrix (Fin m) (Fin m) D) : together φ D (b * c) = together φ D b * together φ D c := by
  have gU : ∀ (p q : Fin m) (d : D), unit' φ p q * (d : R) = d * unit' φ p q := fun p q d => go _ _ d.2
  have row : ∀ i k, unit' φ i k * (b i k : R) * together φ D c = ∑ j, unit' φ i j * ((b i k : R) * (c k j : R)) := fun i k => by
    unfold together
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← mul_assoc (b i k : R), ← gU, ← mul_assoc, ← mul_assoc, unit_mul, if_pos rfl, mul_assoc]
    · intro l _ hl
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_assoc, ← mul_assoc (b i k : R), ← gU, ← mul_assoc, ← mul_assoc, unit_mul, if_neg (Ne.symm hl), zero_mul, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  conv_rhs => rw [together, Finset.sum_mul]
  rw [together]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => row i k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, ← Finset.mul_sum]; push_cast; rfl

theorem has_the_first (x : Matrix (Fin m) (Fin m) ℂ) : together φ D (x.map (algebraMap ℂ D)) = φ x := by
  unfold together unit'
  conv_rhs => rw [matrix_eq_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], map_smul, Matrix.map_apply]
  change φ (single i j 1) * algebraMap ℂ R (x i j) = _
  rw [← Algebra.commutes, ← Algebra.smul_def]

theorem has_the_second (d : D) : together φ D (Matrix.diagonal fun _ => d) = d := by
  unfold together
  have : ∀ i, ∑ j, unit' φ i j * ((Matrix.diagonal (fun _ : Fin m => d) i j : D) : R) = unit' φ i i * (d : R) := fun i => by
    rw [Finset.sum_eq_single i]
    · rw [diagonal_apply_eq]
    · intro j _ hj; rw [diagonal_apply_ne _ (Ne.symm hj)]; simp
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [this]
  rw [← Finset.sum_mul, unit_sum, one_mul]

/-- **Theorem 7(a). A pair is the tensor product.** Where the operations of the two go with one another and make up those of the pair, and the first is a full matrix system, every
operation of the pair has its entries among the operations of the second, in one way only, and they multiply as matrices do. -/
theorem a_pair (go : ∀ (x : Matrix (Fin m) (Fin m) ℂ), ∀ d ∈ D, φ x * d = d * φ x) (all : φ.range ⊔ D = ⊤) :
    Function.Bijective (together φ D) ∧ (∀ b c, together φ D (b * c) = together φ D b * together φ D c) ∧ (∀ b c, together φ D (b + c) = together φ D b + together φ D c) ∧
    (∀ x, together φ D (x.map (algebraMap ℂ D)) = φ x) ∧ ∀ d : D, together φ D (Matrix.diagonal fun _ => d) = d := by
  have add : ∀ b c, together φ D (b + c) = together φ D b + together φ D c := fun b c => by
    unfold together; simp only [Matrix.add_apply, Subalgebra.coe_add, mul_add, Finset.sum_add_distrib]
  refine ⟨⟨in_one_way go, fun r => ?_⟩, together_mul go, add, has_the_first, has_the_second⟩
  have hr : r ∈ Algebra.adjoin ℂ ((φ.range : Set R) ∪ D) := by rw [← Algebra.sup_def, all]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | hx
    · exact ⟨_, has_the_first y⟩
    · exact ⟨_, has_the_second ⟨x, hx⟩⟩
  | algebraMap z => exact ⟨_, (has_the_second (φ := φ) (algebraMap ℂ D z))⟩
  | add x y _ _ hx hy => obtain ⟨b, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy; exact ⟨b + c, add b c⟩
  | mul x y _ _ hx hy => obtain ⟨b, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy; exact ⟨b * c, together_mul go b c⟩

/-- **The products settle the chances.** Theorem 7(b) is proved from this idea in the file `QuestionsOnTheParts`. Two additive rules that agree on every product of an operation of the first and one of the second agree on the pair. -/
theorem products_settle (go : ∀ (x : Matrix (Fin m) (Fin m) ℂ), ∀ d ∈ D, φ x * d = d * φ x) (all : φ.range ⊔ D = ⊤) (p q : R →+ ℂ) (h : ∀ x, ∀ d ∈ D, p (φ x * d) = q (φ x * d)) : p = q := by
  ext r
  obtain ⟨b, rfl⟩ := (a_pair go all).1.2 r
  unfold together
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h _ _ (b i j).2

omit [Algebra ℂ R] in
/-- **Theorem 7(c). Nothing done to the second is noticed at the first.** `K` are the branches of what is done, and `K'` their reverses. -/
theorem not_noticed {κ : Type*} [Fintype κ] (K K' : κ → R) (whole : ∑ k, K' k * K k = 1) (a : R) (go : ∀ k, a * K k = K k * a) : ∑ k, K' k * a * K k = a := by
  have : ∀ k, K' k * a * K k = K' k * K k * a := fun k => by rw [mul_assoc, go, mul_assoc]
  simp only [this]
  rw [← Finset.sum_mul, whole, one_mul]

omit [Algebra ℂ R] in
/-- **The square of the Bell expression.** Two questions on either side, each with the answers 1 and −1. The square of the Bell expression is four less the product of the commutators. So if the two questions of either
side go with one another, the square is four. -/
theorem four_less_the_commutators (a a' b b' : R) (ha : a * a = 1) (ha' : a' * a' = 1) (hb : b * b = 1) (hb' : b' * b' = 1) (h1 : b * a = a * b) (h2 : b' * a = a * b') (h3 : b * a' = a' * b)
    (h4 : b' * a' = a' * b') : (a * b + a * b' + a' * b - a' * b') * (a * b + a * b' + a' * b - a' * b') = 4 - (a * a' - a' * a) * (b * b' - b' * b) := by
  have e : ∀ x y u v : R, u * y = y * u → (x * u) * (y * v) = (x * y) * (u * v) := fun x y u v h => by rw [mul_assoc, ← mul_assoc u, h, mul_assoc, ← mul_assoc]
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  rw [e a a b b h1, e a a b b' h1, e a a' b b h3, e a a' b b' h3, e a a b' b h2, e a a b' b' h2, e a a' b' b h4, e a a' b' b' h4, e a' a b b h1, e a' a b b' h1, e a' a' b b h3, e a' a' b b' h3,
    e a' a b' b h2, e a' a b' b' h2, e a' a' b' b h4, e a' a' b' b' h4, ha, ha', hb, hb', show (4 : R) = 1 + 1 + 1 + 1 by norm_num]
  noncomm_ring

end PaperFive

#print axioms PaperFive.a_pair
#print axioms PaperFive.four_less_the_commutators
