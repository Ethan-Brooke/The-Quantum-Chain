/-
Paper 5, Proposition D and Example 8: two systems when the first is not a full matrix system.

The first system has sectors, each a full matrix system. The pair is then made of one block for each sector, with entries among the operations of the second system. It is the tensor product exactly when no sector of
the first excludes anything of the second. If the second has sectors too, this says that every sector of the one occurs together with every sector of the other. The example has three of the four combinations.
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open Matrix

namespace PaperFive

variable {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

/-- the operations of a system with the sectors `i`, each made of the matrices of `m i` rows -/
abbrev InSectors (m : ι → ℕ) : Type _ := ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ

variable (φ : InSectors m →ₐ[ℂ] R) (D : Subalgebra ℂ R)

/-- within sector `i`, from place `q` to place `p` -/
noncomputable def unitIn (i : ι) (p q : Fin (m i)) : R := φ (Pi.single i (single p q 1))

/-- the question whether the first system is in sector `i` -/
noncomputable def sector (i : ι) : R := φ (Pi.single i 1)

omit [Fintype ι] in
theorem unitIn_mul (i : ι) (p q k l : Fin (m i)) : unitIn φ i p q * unitIn φ i k l = if q = k then unitIn φ i p l else 0 := by
  unfold unitIn
  rw [← map_mul, ← Pi.single_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne _ _ _ _ h, Pi.single_zero, map_zero]

omit [Fintype ι] in
theorem unitIn_apart {i j : ι} (h : i ≠ j) (p q : Fin (m i)) (k l : Fin (m j)) : unitIn φ i p q * unitIn φ j k l = 0 := by
  unfold unitIn
  rw [← map_mul, show (Pi.single i (single p q 1) * Pi.single j (single k l 1) : InSectors m) = 0 from ?_, map_zero]
  funext t
  rw [Pi.mul_apply, Pi.zero_apply]
  by_cases ti : t = i
  · subst ti; rw [Pi.single_eq_of_ne h, mul_zero]
  · rw [Pi.single_eq_of_ne ti, zero_mul]

omit [Fintype ι] in
theorem unitIn_sum (i : ι) : ∑ p, unitIn φ i p p = sector φ i := by
  unfold unitIn sector
  rw [← map_sum]; congr 1
  funext t
  rw [Finset.sum_apply]
  by_cases ti : t = i
  · subst ti; simp only [Pi.single_eq_same]
    ext a b; simp [Matrix.sum_apply, single_apply, Matrix.one_apply, ite_and, eq_comm]
  · simp [Pi.single_eq_of_ne ti]

theorem sector_sum : ∑ i, sector φ i = 1 := by
  unfold sector
  rw [← map_sum, ← map_one φ]; congr 1
  exact Finset.univ_sum_single (1 : InSectors m)

/-- the operation of the pair with the blocks `b` -/
noncomputable def blocks (b : ∀ i, Matrix (Fin (m i)) (Fin (m i)) D) : R := ∑ i, ∑ p, ∑ q, unitIn φ i p q * (b i p q : R)

variable {φ D}

/-- what a unit does to the pair: it picks one row of one block -/
theorem row (go : ∀ (x : InSectors m), ∀ d ∈ D, φ x * d = d * φ x) (c : ∀ i, Matrix (Fin (m i)) (Fin (m i)) D) (i : ι) (p q : Fin (m i)) (d : D) :
    unitIn φ i p q * (d : R) * blocks φ D c = ∑ l, unitIn φ i p l * ((d : R) * (c i q l : R)) := by
  have g : ∀ (j : ι) (k l : Fin (m j)) (e : D), unitIn φ j k l * (e : R) = e * unitIn φ j k l := fun j k l e => go _ _ e.2
  have term : ∀ (j : ι) (k l : Fin (m j)) (e : D), unitIn φ i p q * (d : R) * (unitIn φ j k l * (e : R)) = unitIn φ i p q * unitIn φ j k l * ((d : R) * e) := fun j k l e => by
    rw [mul_assoc, ← mul_assoc (d : R), ← g, ← mul_assoc, ← mul_assoc, mul_assoc]
  unfold blocks
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, Finset.sum_eq_single q]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [term, unitIn_mul, if_pos rfl]
    · intro k _ hk
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l _ => by rw [term, unitIn_mul, if_neg (Ne.symm hk), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [term, unitIn_apart φ (Ne.symm hj), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem blocks_mul (go : ∀ (x : InSectors m), ∀ d ∈ D, φ x * d = d * φ x) (b c : ∀ i, Matrix (Fin (m i)) (Fin (m i)) D) : blocks φ D (b * c) = blocks φ D b * blocks φ D c := by
  conv_rhs => rw [blocks, Finset.sum_mul]
  rw [blocks]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun q _ => row go c i p q (b i p q), Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.mul_apply, Matrix.mul_apply, ← Finset.mul_sum]; push_cast; rfl

/-- the entries of a block are read off again, as far as the sector allows -/
theorem entryIn (go : ∀ (x : InSectors m), ∀ d ∈ D, φ x * d = d * φ x) (b : ∀ i, Matrix (Fin (m i)) (Fin (m i)) D) (i : ι) (p q : Fin (m i)) :
    ∑ k, unitIn φ i k p * blocks φ D b * unitIn φ i q k = sector φ i * (b i p q : R) := by
  have g : ∀ (k l : Fin (m i)) (e : D), unitIn φ i k l * (e : R) = e * unitIn φ i k l := fun k l e => go _ _ e.2
  have one : ∀ k, unitIn φ i k p * blocks φ D b * unitIn φ i q k = unitIn φ i k k * (b i p q : R) := fun k => by
    have := row go b i k p 1
    rw [OneMemClass.coe_one, mul_one] at this
    rw [this, Finset.sum_mul, Finset.sum_eq_single q]
    · rw [one_mul, mul_assoc, ← g, ← mul_assoc, unitIn_mul, if_pos rfl]
    · intro l _ hl; rw [one_mul, mul_assoc, ← g, ← mul_assoc, unitIn_mul, if_neg hl, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun k _ => one k, ← Finset.sum_mul, unitIn_sum]

theorem blocks_first (x : InSectors m) : blocks φ D (fun i => (x i).map (algebraMap ℂ D)) = φ x := by
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  unfold blocks
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (x i) : InSectors m) = ∑ p, ∑ q, x i p q • (Pi.single i (single p q (1 : ℂ)) : InSectors m) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    by_cases ti : t = i
    · subst ti; simp only [Pi.single_eq_same]
      conv_lhs => rw [matrix_eq_sum_single (x t)]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [smul_single, smul_eq_mul, mul_one]
    · simp [Pi.single_eq_of_ne ti]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  change unitIn φ i p q * algebraMap ℂ R (x i p q) = _
  rw [← Algebra.commutes, ← Algebra.smul_def]; rfl

theorem blocks_second (d : D) : blocks φ D (fun _ => Matrix.diagonal fun _ => d) = d := by
  unfold blocks
  have : ∀ i, ∑ p, ∑ q, unitIn φ i p q * ((Matrix.diagonal (fun _ : Fin (m i) => d) p q : D) : R) = sector φ i * (d : R) := fun i => by
    rw [← unitIn_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · rw [diagonal_apply_eq]
    · intro q _ hq; rw [diagonal_apply_ne _ (Ne.symm hq)]; simp
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [this]
  rw [← Finset.sum_mul, sector_sum, one_mul]

theorem blocks_add (b c : ∀ i, Matrix (Fin (m i)) (Fin (m i)) D) : blocks φ D (b + c) = blocks φ D b + blocks φ D c := by
  unfold blocks; simp only [Pi.add_apply, Matrix.add_apply, Subalgebra.coe_add, mul_add, Finset.sum_add_distrib]

/-- **A pair whose first system has sectors.** Every operation of the pair consists of one block for each sector, with entries among the operations of the second system, and blocks multiply as matrices do. The
entries are settled by the operation, so that the pair is the tensor product, exactly when no sector of the first excludes an operation of the second that is not zero -/
theorem a_pair_with_sectors (some : ∀ i, 0 < m i) (go : ∀ (x : InSectors m), ∀ d ∈ D, φ x * d = d * φ x) (all : φ.range ⊔ D = ⊤) :
    Function.Surjective (blocks φ D) ∧ (∀ b c, blocks φ D (b * c) = blocks φ D b * blocks φ D c) ∧ (∀ b c, blocks φ D (b + c) = blocks φ D b + blocks φ D c) ∧
    (∀ x, blocks φ D (fun i => (x i).map (algebraMap ℂ D)) = φ x) ∧ (∀ d : D, blocks φ D (fun _ => Matrix.diagonal fun _ => d) = d) ∧
    (Function.Injective (blocks φ D) ↔ ∀ i, ∀ d : D, sector φ i * (d : R) = 0 → d = 0) := by
  refine ⟨fun r => ?_, blocks_mul go, blocks_add, blocks_first, blocks_second, fun inj i d h => ?_, fun meet b c h => ?_⟩
  · have hr : r ∈ Algebra.adjoin ℂ ((φ.range : Set R) ∪ D) := by rw [← Algebra.sup_def, all]; trivial
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨y, rfl⟩ | hx
      · exact ⟨_, blocks_first y⟩
      · exact ⟨_, blocks_second ⟨x, hx⟩⟩
    | algebraMap z => exact ⟨_, (blocks_second (φ := φ) (algebraMap ℂ D z))⟩
    | add x y _ _ hx hy => obtain ⟨b, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy; exact ⟨b + c, blocks_add b c⟩
    | mul x y _ _ hx hy => obtain ⟨b, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy; exact ⟨b * c, blocks_mul go b c⟩
  · -- a block that holds `d` in sector `i` alone gives nothing
    let b : ∀ t, Matrix (Fin (m t)) (Fin (m t)) D := fun t => if t = i then Matrix.diagonal fun _ => d else 0
    have z : blocks φ D b = blocks φ D 0 := by
      have l : blocks φ D b = sector φ i * (d : R) := by
        unfold blocks
        rw [Finset.sum_eq_single i]
        · rw [← unitIn_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · simp [b]
          · intro q _ hq; simp [b, diagonal_apply_ne _ (Ne.symm hq)]
          · exact fun h => absurd (Finset.mem_univ _) h
        · intro t _ ht; simp [b, ht]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [l, h]; simp [blocks]
    have := congrFun (congrFun (congrFun (inj z) i) ⟨0, some i⟩) ⟨0, some i⟩
    simpa [b] using this
  · refine funext fun i => Matrix.ext fun p q => ?_
    have e : sector φ i * ((b i p q - c i p q : D) : R) = 0 := by
      rw [Subalgebra.coe_sub, mul_sub, ← entryIn go b, ← entryIn go c, h, sub_self]
    exact sub_eq_zero.1 (meet i _ e)

omit [Fintype ι] in
/-- **When the second system has sectors too.** No sector of the first excludes anything of the second as soon as every sector of the first occurs together with every sector of the second -/
theorem every_sector_with_every_sector {κ : Type*} [Fintype κ] [DecidableEq κ] {n : κ → ℕ} (ψ : InSectors n →ₐ[ℂ] R) (go : ∀ (x : InSectors m) (y : InSectors n), φ x * ψ y = ψ y * φ x)
    (meet : ∀ i j, sector φ i * sector ψ j ≠ 0) (i : ι) (y : InSectors n) (h : sector φ i * ψ y = 0) : y = 0 := by
  funext j; ext p q
  by_contra ne
  have e : ∑ k, unitIn ψ j k p * ψ y * unitIn ψ j q k = y j p q • sector ψ j := by
    have one : ∀ k, unitIn ψ j k p * ψ y * unitIn ψ j q k = y j p q • unitIn ψ j k k := fun k => by
      unfold unitIn
      rw [← map_mul, ← map_mul, ← map_smul]; congr 1
      funext t
      rw [Pi.mul_apply, Pi.mul_apply, Pi.smul_apply]
      by_cases tj : t = j
      · subst tj; simp only [Pi.single_eq_same]
        ext a b
        rw [Matrix.single_mul_mul_single]; simp [Matrix.smul_apply, single_apply]
      · simp [Pi.single_eq_of_ne tj]
    rw [Finset.sum_congr rfl fun k _ => one k, ← Finset.smul_sum, unitIn_sum]
  have z : sector φ i * (y j p q • sector ψ j) = 0 := by
    rw [← e, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have c : sector φ i * unitIn ψ j k p = unitIn ψ j k p * sector φ i := go _ _
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc (unitIn ψ j k p), h, mul_zero, zero_mul]
  rw [mul_smul_comm] at z
  exact meet i j ((smul_eq_zero.1 z).resolve_left ne)

omit [Fintype ι] in
/-- And the other way round: if no sector of the first excludes anything of the second, every sector occurs together with every other -/
theorem no_pair_is_missing {κ : Type*} [DecidableEq κ] {n : κ → ℕ} (ψ : InSectors n →ₐ[ℂ] R) (some : ∀ j, 0 < n j)
    (all : ∀ i, ∀ y : InSectors n, sector φ i * ψ y = 0 → y = 0) (i : ι) (j : κ) : sector φ i * sector ψ j ≠ 0 := fun h => by
  have := congrFun (congrFun (congrFun (all i _ h) j) ⟨0, some j⟩) ⟨0, some j⟩
  simp at this

/-- **Three of four.** Two systems of two sectors each, both classical, act on three places. Each is there in full, they go with one another and share the number `i`, and together they make up everything that acts on the
three places. The second sector of the first never occurs with the second sector of the second. So the pair is not the tensor product, which would have four -/
theorem three_of_four : let f : ℂ × ℂ → Fin 3 → ℂ := fun x => ![x.1, x.1, x.2]; let g : ℂ × ℂ → Fin 3 → ℂ := fun y => ![y.1, y.2, y.1]
    Function.Injective f ∧ Function.Injective g ∧ (∀ x x', f (x * x') = f x * f x') ∧ (∀ y y', g (y * y') = g y * g y') ∧ (∀ z : ℂ, f (z, z) = g (z, z)) ∧
    (∀ r : Fin 3 → ℂ, r = f (1, 0) * g (r 0, r 1) + f (0, 1) * g (r 2, 0)) ∧ f (0, 1) * g (0, 1) = 0 := by
  intro f g
  refine ⟨fun x x' h => ?_, fun y y' h => ?_, fun x x' => ?_, fun y y' => ?_, fun z => ?_, fun r => ?_, ?_⟩
  · have a := congrFun h 0; have b := congrFun h 2; simp [f] at a b; exact Prod.ext a b
  · have a := congrFun h 0; have b := congrFun h 1; simp [g] at a b; exact Prod.ext a b
  · funext i; fin_cases i <;> simp [f]
  · funext i; fin_cases i <;> simp [g]
  · funext i; fin_cases i <;> simp [f, g]
  · funext i; fin_cases i <;> simp [f, g]
  · funext i; fin_cases i <;> simp [f, g]

end PaperFive

#print axioms PaperFive.a_pair_with_sectors
#print axioms PaperFive.every_sector_with_every_sector
#print axioms PaperFive.no_pair_is_missing
#print axioms PaperFive.three_of_four
