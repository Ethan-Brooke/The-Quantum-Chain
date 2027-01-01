/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalSpace
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Which way a thing goes is decided by its rings, and why there are three dimensions

What can go this way or that has two rings at a place at least, and its rings decide. Then three dimensions follow without a grid and without axes.

1. *Any places at all.* How much of the thing goes to each place is what a question of its own rings is paid: a positive operator for each place, and they add up to one.
2. *Where no place is told from another.* A step that is the same at every place of a real space carries a thing of one ring all one way.
3. *There and back.* With two ways the step asks one yes-or-no question.
4. *A space of any number of dimensions.* The rings can have a say in every direction exactly if there are three dimensions or fewer, and the way round that they turn shows exactly if there are three.

*What is assumed.* That a step is the same at every place, that it goes by finitely many ways, and, for the number three, that the rings have a say in every direction and that the way round shows. The file uses `MinimalSpace` and `MinimalThree`.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace Minimal.Goes

open Three (three along along_adj along_trace along_three along_twice adj_two all_there_is hands)

variable {n : ℕ}

/-! ## 1. Any places at all -/

section places
variable {X : Type*}

/-- how much comes to place `y` of a thing that stands at `x`, its rings with the numbers `a`. `W` is what a run does. There are `n` rings at each place -/
noncomputable def comes (W : Matrix (X × Fin n) (X × Fin n) ℂ) (x y : X) (a : Fin n → ℂ) : ℝ := ∑ i, normSq (∑ j, W (y, i) (x, j) * a j)

/-- the part of `W` that goes from `x` to `y` -/
def part (W : Matrix (X × Fin n) (X × Fin n) ℂ) (x y : X) : Matrix (Fin n) (Fin n) ℂ := of fun i j => W (y, i) (x, j)

theorem size_is (B : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) : star a ⬝ᵥ ((Bᴴ * B) *ᵥ a) = ((∑ i, normSq ((B *ᵥ a) i) : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, normSq_eq_conj_mul_self, ofReal_sum]

/-- **1. Its rings decide.** Let what is done be such that it can be undone. Then how much of the thing goes to each place is what a question of its own rings is paid. The questions, one for each place, come to the whole. Nothing is asked of the places -/
theorem its_rings_decide [Fintype X] [DecidableEq X] (W : Matrix (X × Fin n) (X × Fin n) ℂ) (undo : Wᴴ * W = 1) (x : X) :
    (∀ y, ((part W x y)ᴴ * part W x y).PosSemidef) ∧ ∑ y, (part W x y)ᴴ * part W x y = 1 ∧
    ∀ y a, ((comes W x y a : ℝ) : ℂ) = star a ⬝ᵥ (((part W x y)ᴴ * part W x y) *ᵥ a) := by
  refine ⟨fun y => posSemidef_conjTranspose_mul_self _, ?_, fun y a => ?_⟩
  · ext j k
    have := congrFun (congrFun undo (x, j)) (x, k)
    rw [mul_apply, Fintype.sum_prod_type] at this
    rw [Matrix.sum_apply]; simp only [mul_apply, conjTranspose_apply, part, of_apply] at this ⊢
    rw [this, one_apply, one_apply]; simp
  · rw [size_is]; rfl

/-- **2. One ring has no say.** With one ring at a place, two things that stand there and are of one size go alike -/
theorem one_ring_has_no_say (W : Matrix (X × Fin 1) (X × Fin 1) ℂ) (x y : X) (a b : Fin 1 → ℂ) (same : normSq (a 0) = normSq (b 0)) : comes W x y a = comes W x y b := by
  simp only [comes, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_mul, same]

/-- **3. So two rings at least.** If of two things at one place and of one size the one goes otherwise than the other, there are two rings at a place or more -/
theorem two_rings_at_least (W : Matrix (X × Fin n) (X × Fin n) ℂ) (x y : X) (a b : Fin n → ℂ) (same : ∑ i, normSq (a i) = ∑ i, normSq (b i)) (other : comes W x y a ≠ comes W x y b) : 2 ≤ n := by
  match n, W, a, b, same, other with
  | 0, _, _, _, _, o => exact absurd (by simp [comes]) o
  | 1, W, a, b, s, o => exact absurd (one_ring_has_no_say W x y a b (by simpa using s)) o
  | k + 2, _, _, _, _, _ => omega

/-- on the page: a run of lines that records nothing is such a thing done, however its rings are shared out among places -/
theorem a_run_can_be_undone [Fintype X] [DecidableEq X] {r m : ℕ} (σ : Fin m → Equiv.Perm (Fin r)) (u : List (Simple.Step r m)) (e : X × Fin n ≃ Fin r) :
    ((Simple.M σ u).submatrix e e)ᴴ * (Simple.M σ u).submatrix e e = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, Simple.run_unitary, submatrix_one_equiv]

end places

/-! ## 2. Where no place is told from another -/

section alike
variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- **a step that is the same at every place.** From wherever it stands, what is on the rings goes on by `h` with the table `A h`. The ways `h` are finitely many. And it keeps what any two things read of one another -/
structure Alike (S : Finset V) (A : V → Matrix (Fin n) (Fin n) ℂ) : Prop where
  ways : ∀ h, h ∉ S → A h = 0
  keeps : ∀ (x x' : V) (a b : Fin n → ℂ), ∑ h ∈ S, star (A h *ᵥ a) ⬝ᵥ (A (x + h - x') *ᵥ b) = if x = x' then star a ⬝ᵥ b else 0

variable {S : Finset V} {A : V → Matrix (Fin n) (Fin n) ℂ}

theorem form_ext {B C : Matrix (Fin n) (Fin n) ℂ} (h : ∀ a b, star a ⬝ᵥ (B *ᵥ b) = star a ⬝ᵥ (C *ᵥ b)) : B = C := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [← Pi.single_star] using this

/-- the same said of the tables -/
theorem keeps_iff : (∀ (x x' : V) (a b : Fin n → ℂ), ∑ h ∈ S, star (A h *ᵥ a) ⬝ᵥ (A (x + h - x') *ᵥ b) = if x = x' then star a ⬝ᵥ b else 0) ↔
    ∀ g, ∑ h ∈ S, (A h)ᴴ * A (h + g) = if g = 0 then 1 else 0 := by
  have e : ∀ (g : V) (a b : Fin n → ℂ), ∑ h ∈ S, star (A h *ᵥ a) ⬝ᵥ (A (h + g) *ᵥ b) = star a ⬝ᵥ ((∑ h ∈ S, (A h)ᴴ * A (h + g)) *ᵥ b) := fun g a b => by
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  constructor
  · intro k g
    refine form_ext fun a b => ?_
    rw [← e]
    have := k g 0 a b
    simp only [sub_zero, add_comm g] at this
    rw [this]; split_ifs <;> simp
  · intro k x x' a b
    have : ∀ h, x + h - x' = h + (x - x') := fun h => by abel
    simp only [this]; rw [e, k]
    simp only [sub_eq_zero]; split_ifs <;> simp

theorem Alike.table (k : Alike S A) (g : V) : ∑ h ∈ S, (A h)ᴴ * A (h + g) = if g = 0 then 1 else 0 := keeps_iff.1 k.keeps g

omit [DecidableEq V] in
/-- among sums of steps from two lists, one at least is had in one way only. This is Mathlib's, said of a space over the real numbers -/
theorem one_way_only [Module ℝ V] : UniqueSums V := @TwoUniqueSums.toUniqueSums V _ (TwoUniqueSums.of_injective_addHom _ (Module.Basis.ofVectorSpace ℝ V).repr.injective inferInstance)

/-- **4. One ring at a place is only carried.** Where no place is told from another, a thing of one ring to a place goes one way, all of it, whatever is on its rings -/
theorem one_ring_is_carried [Module ℝ V] {A : V → Matrix (Fin 1) (Fin 1) ℂ} (k : Alike S A) : ∃ h, ∀ h', h' ≠ h → A h' = 0 := by
  let T := S.filter fun h => A h ≠ 0
  have inT : ∀ h, h ∈ T ↔ A h ≠ 0 := fun h => by
    simp only [T, Finset.mem_filter, and_iff_right_iff_imp]; exact fun a => by_contra fun c => a (k.ways h c)
  have : UniqueSums V := one_way_only
  by_contra c; push Not at c
  obtain ⟨a, -, ha⟩ := c 0
  obtain ⟨b, hba, hb⟩ := c a
  have two : 1 < T.card := Finset.one_lt_card.2 ⟨a, (inT a).2 ha, b, (inT b).2 hb, hba.symm⟩
  have ne : T.Nonempty := ⟨a, (inT a).2 ha⟩
  obtain ⟨x, hx, y', hy', un⟩ := UniqueSums.uniqueAdd_of_nonempty (G := V) ne (ne.image fun h => -h)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
  have xy : x ≠ y := by
    rintro rfl
    obtain ⟨z, hz, zx⟩ : ∃ z ∈ T, z ≠ x := Finset.exists_mem_ne two x
    exact zx (un hz (Finset.mem_image_of_mem _ hz) (by simp)).1
  have t := k.table (x - y)
  rw [if_neg (sub_ne_zero.2 xy), Finset.sum_eq_single y] at t
  · have t := congrFun (congrFun t 0) 0
    rw [show y + (x - y) = x by abel, mul_apply, Fin.sum_univ_one] at t
    simp only [conjTranspose_apply, Matrix.zero_apply, mul_eq_zero, star_eq_zero] at t
    rcases t with t | t
    · exact (inT y).1 hy (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact t)
    · exact (inT x).1 hx (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact t)
  · intro h _ hy2
    by_contra q
    have h1 : A h ≠ 0 := fun e => q (by rw [e]; simp)
    have h2 : A (h + (x - y)) ≠ 0 := fun e => q (by rw [e]; simp)
    have := (un ((inT _).2 h2) (Finset.mem_image_of_mem _ ((inT _).2 h1)) (by abel)).2
    exact hy2 (neg_injective this)
  · intro h; exact absurd (Finset.mem_filter.1 hy).1 h

/-- **5. So what can go this way or that has two rings at a place, or more** -/
theorem this_way_or_that_takes_two [Module ℝ V] (k : Alike S A) {h h' : V} (ne : h ≠ h') (a : A h ≠ 0) (a' : A h' ≠ 0) : 2 ≤ n := by
  match n, A, k, a, a' with
  | 0, _, _, a, _ => exact absurd (by ext i; exact i.elim0) a
  | 1, A, k, a, a' =>
    obtain ⟨g, hg⟩ := one_ring_is_carried k
    exact absurd ((not_imp_comm.1 (hg h) a).trans (not_imp_comm.1 (hg h') a').symm) ne
  | j + 2, _, _, _, _ => omega

/-- how much goes on by `h` is what a question of the rings is paid, and these come to the whole -/
theorem which_way (k : Alike S A) : (∀ h, ((A h)ᴴ * A h).PosSemidef) ∧ ∑ h ∈ S, (A h)ᴴ * A h = 1 ∧ ∀ h a, star a ⬝ᵥ (((A h)ᴴ * A h) *ᵥ a) = ((∑ i, normSq ((A h *ᵥ a) i) : ℝ) : ℂ) :=
  ⟨fun h => posSemidef_conjTranspose_mul_self _, by simpa using k.table 0, fun h a => size_is _ a⟩

/-! ## 3. There and back -/

/-- **6. With two ways, it is a plain yes or no.** Then the step is this and nothing else: ask the rings one question that has yes and no for its only answers. On yes go the one way, on no the other. Then change the rings -/
theorem there_and_back [Module ℝ V] {h h' : V} (ne : h ≠ h') (k : Alike {h, h'} A) :
    ∃ U P : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ Pᴴ = P ∧ P * P = P ∧ A h = U * P ∧ A h' = U * (1 - P) := by
  have two : ∀ g : V, g ≠ 0 → g + g ≠ 0 := by
    intro g g0 e
    have t : (2 : ℝ) • g = 0 := by rw [two_smul, e]
    exact g0 ((smul_eq_zero.1 t).resolve_left two_ne_zero)
  have cross : ∀ {x y : V}, x ≠ y → ({x, y} : Finset V) = {h, h'} → (A x)ᴴ * A y = 0 := fun {x y} xy e => by
    have t := k.table (y - x)
    rw [if_neg (sub_ne_zero.2 xy.symm), ← e, Finset.sum_pair xy, show x + (y - x) = y by abel, k.ways (y + (y - x)), mul_zero, add_zero] at t
    · exact t
    · rw [← e]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun q => two (y - x) (sub_ne_zero.2 xy.symm) ?_, fun q => sub_ne_zero.2 xy.symm (add_eq_left.1 q)⟩
      rw [show y - x + (y - x) = y + (y - x) - x by abel, q, sub_self]
  have c1 := cross ne rfl
  have c2 := cross ne.symm (Finset.pair_comm _ _)
  have s : (A h)ᴴ * A h + (A h')ᴴ * A h' = 1 := by have := k.table 0; rwa [Finset.sum_pair ne, add_zero, add_zero, if_pos rfl] at this
  have uu : (A h + A h')ᴴ * (A h + A h') = 1 := by rw [conjTranspose_add, add_mul, mul_add, mul_add, c1, c2, add_zero, zero_add, s]
  have uu' : (A h + A h') * (A h + A h')ᴴ = 1 := mul_eq_one_comm.1 uu
  have e1 : (A h + A h') * ((A h)ᴴ * A h) = A h := by
    have : (A h + A h')ᴴ * A h = (A h)ᴴ * A h := by rw [conjTranspose_add, add_mul, c2, add_zero]
    rw [← this, ← Matrix.mul_assoc, uu', Matrix.one_mul]
  refine ⟨A h + A h', (A h)ᴴ * A h, uu, by rw [conjTranspose_mul, conjTranspose_conjTranspose], ?_, e1.symm, ?_⟩
  · have := congrArg (fun B => (A h)ᴴ * B) e1
    simp only [← Matrix.mul_assoc, Matrix.mul_add, c1, add_zero] at this
    rw [← Matrix.mul_assoc]; exact this
  · rw [Matrix.mul_sub, Matrix.mul_one, e1, add_sub_cancel_left]

/-- **a case that fails.** Let there be two places only, so that to go on twice is to be back. Then one ring can go this way or that. What bars it in a space is that no way leads round -/
theorem round_a_ring_one_ring_can : ∃ A : ZMod 2 → Matrix (Fin 1) (Fin 1) ℂ, Alike Finset.univ A ∧ A 0 ≠ 0 ∧ A 1 ≠ 0 := by
  have o : (1 : ZMod 2) ≠ 0 := by decide
  have oo : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨fun h => of fun _ _ => if h = 0 then (1 + I) / 2 else (1 - I) / 2, ⟨fun h hh => absurd (Finset.mem_univ h) hh, keeps_iff.2 fun g => ?_⟩, fun e => ?_, fun e => ?_⟩
  · rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair o.symm]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rcases (by decide : ∀ g : ZMod 2, g = 0 ∨ g = 1) g with rfl | rfl
    · apply Complex.ext <;> simp [mul_apply, o] <;> norm_num
    · apply Complex.ext <;> simp [mul_apply, o, oo] <;> norm_num
  · have := congrArg Complex.re (congrFun (congrFun e 0) 0); simp at this
  · have := congrArg Complex.re (congrFun (congrFun e 0) 0); simp [o] at this

end alike

/-! ## 4. A space of any number of dimensions -/

section space
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Module ℝ V] {S : Finset V} {A : V → Matrix (Fin 2) (Fin 2) ℂ}

/-- what a step does to a wave that is flat: the same at every place, and carried nowhere -/
noncomputable def flat (S : Finset V) (A : V → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := ∑ h ∈ S, A h

/-- **how it goes along `p`.** `p` measures how far each way goes in one direction. The way each `h` goes is counted by `p h` -/
noncomputable def going (S : Finset V) (A : V → Matrix (Fin n) (Fin n) ℂ) (p : V →ₗ[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℂ := (flat S A)ᴴ * ∑ h ∈ S, ((p h : ℝ) : ℂ) • A h

omit [Module ℝ V] in
/-- sums over two ways, put in order of the step between them -/
theorem by_steps {A : V → Matrix (Fin n) (Fin n) ℂ} (k : Alike S A) (f : V → ℂ) : ∑ x ∈ S, ∑ y ∈ S, f (y - x) • ((A x)ᴴ * A y) = f 0 • 1 := by
  let D : Finset V := insert 0 ((S ×ˢ S).image fun q => q.2 - q.1)
  have one : ∀ x ∈ S, ∑ y ∈ S, f (y - x) • ((A x)ᴴ * A y) = ∑ g ∈ D, f g • ((A x)ᴴ * A (x + g)) := by
    intro x hx
    have inj : Set.InjOn (fun y => y - x) (S : Set V) := fun a _ b _ e => sub_left_injective e
    have : ∑ y ∈ S, f (y - x) • ((A x)ᴴ * A y) = ∑ g ∈ S.image fun y => y - x, f g • ((A x)ᴴ * A (x + g)) := by
      rw [Finset.sum_image inj]; exact Finset.sum_congr rfl fun y _ => by rw [add_sub_cancel]
    rw [this]
    refine Finset.sum_subset (fun g hg => ?_) fun g _ hg => ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩)
    · rw [k.ways (x + g) fun h => hg (Finset.mem_image.2 ⟨x + g, h, add_sub_cancel_left x g⟩), mul_zero, smul_zero]
  rw [Finset.sum_congr rfl one, Finset.sum_comm]
  have two : ∀ g ∈ D, ∑ x ∈ S, f g • ((A x)ᴴ * A (x + g)) = if g = 0 then f 0 • 1 else 0 := fun g _ => by
    rw [← Finset.smul_sum, k.table g]; split_ifs with h
    · rw [h]
    · rw [smul_zero]
  rw [Finset.sum_congr rfl two, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self _ _)]

omit [Module ℝ V] in
/-- a flat wave can be brought back -/
theorem flat_undone {A : V → Matrix (Fin n) (Fin n) ℂ} (k : Alike S A) : (flat S A)ᴴ * flat S A = 1 := by
  have := by_steps k fun _ => 1
  simp only [one_smul] at this
  rw [← this, flat, conjTranspose_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _

/-- how it goes along `p` is something that can be asked of its rings -/
theorem going_adj {A : V → Matrix (Fin n) (Fin n) ℂ} (k : Alike S A) (p : V →ₗ[ℝ] ℝ) : (going S A p)ᴴ = going S A p := by
  have b := by_steps k fun g => ((p g : ℝ) : ℂ)
  rw [map_zero, ofReal_zero, zero_smul] at b
  have l : going S A p = ∑ x ∈ S, ∑ y ∈ S, ((p y : ℝ) : ℂ) • ((A x)ᴴ * A y) := by
    rw [going, flat, conjTranspose_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => Matrix.mul_smul _ _ _
  have r : (going S A p)ᴴ = ∑ x ∈ S, ∑ y ∈ S, ((p x : ℝ) : ℂ) • ((A x)ᴴ * A y) := by
    rw [going, conjTranspose_mul, conjTranspose_conjTranspose, flat, conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [conjTranspose_smul, Matrix.smul_mul, RCLike.star_def, conj_ofReal]
  rw [r, ← sub_eq_zero, l, ← neg_eq_zero, neg_sub, ← Finset.sum_sub_distrib, ← b]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [← sub_smul, map_sub, ofReal_sub]

/-- what a step does to a wave that gains `p h` over the way `h` -/
noncomputable def onWave (S : Finset V) (A : V → Matrix (Fin n) (Fin n) ℂ) (p : V →ₗ[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℂ := ∑ h ∈ S, Complex.exp (-(((p h : ℝ) : ℂ) * I)) • A h

omit [DecidableEq V] in
/-- **7. That is how a long wave goes.** For long waves a step does what it does to a flat one, and then turns it by `going` -/
theorem a_long_wave (p : V →ₗ[ℝ] ℝ) (i j : Fin 2) : HasDerivAt (fun ε : ℝ => ((flat S A)ᴴ * onWave S A (ε • p)) i j) (-(I * going S A p i j)) 0 := by
  have e : ∀ ε : ℝ, ((flat S A)ᴴ * onWave S A (ε • p)) i j = ∑ h ∈ S, Complex.exp (-((((ε * p h : ℝ)) : ℂ) * I)) * ((flat S A)ᴴ * A h) i j := fun ε => by
    rw [onWave, Finset.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun h _ => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; rfl
  have g : -(I * going S A p i j) = ∑ h ∈ S, (-(((p h : ℝ) : ℂ) * I)) * ((flat S A)ᴴ * A h) i j := by
    rw [going, Finset.mul_sum, Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun h _ => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring
  simp only [e]; rw [g]
  refine HasDerivAt.fun_sum fun h _ => HasDerivAt.mul_const ?_ _
  have d : HasDerivAt (fun ε : ℝ => -((((ε * p h : ℝ)) : ℂ) * I)) (-(((p h : ℝ) : ℂ) * I)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (p h)).ofReal_comp.mul_const I).neg
    simp only [id, one_mul] at this; exact this
  have := d.cexp
  simpa using this

/-- **there and back again.** Where the two ways are one way and the way back, how it goes is how far the way goes, times what the question pays: one for yes and one off for no -/
theorem going_there_and_back {A : V → Matrix (Fin n) (Fin n) ℂ} {v : V} (v0 : v ≠ -v) {U P : Matrix (Fin n) (Fin n) ℂ} (u : Uᴴ * U = 1) (a : A v = U * P) (b : A (-v) = U * (1 - P)) (p : V →ₗ[ℝ] ℝ) :
    going {v, -v} A p = ((p v : ℝ) : ℂ) • (P - (1 - P)) := by
  rw [going, flat, Finset.sum_pair v0, Finset.sum_pair v0, a, b, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, map_neg, ofReal_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, u, Matrix.one_mul]

/-- what goes all one way goes alike whatever its rings -/
theorem all_one_way {A : V → Matrix (Fin n) (Fin n) ℂ} (k : Alike S A) {h : V} (one : ∀ h', h' ≠ h → A h' = 0) (p : V →ₗ[ℝ] ℝ) : going S A p = ((p h : ℝ) : ℂ) • 1 := by
  have e : ∑ x ∈ S, ((p x : ℝ) : ℂ) • A x = ((p h : ℝ) : ℂ) • flat S A := by
    rw [flat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases c : x = h
    · rw [c]
    · rw [one x c, smul_zero, smul_zero]
  rw [going, e, Matrix.mul_smul, flat_undone k]

/-- along `p` everything goes alike, whatever its rings: they have no say in that direction -/
def NoSay (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ) (p : V →ₗ[ℝ] ℝ) : Prop := ∃ c : ℝ, going S A p = (c : ℂ) • 1

/-- where the question points that says how it goes along `p` -/
noncomputable def arrow (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ) : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := three (going S A p)
  map_add' p q := by
    have : going S A (p + q) = going S A p + going S A q := by
      rw [going, going, going, ← Matrix.mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun h _ => by rw [← add_smul]; simp
    rw [this]; ext i; fin_cases i <;> simp [three] <;> ring
  map_smul' c p := by
    have : going S A (c • p) = (c : ℂ) • going S A p := by
      rw [going, going, ← Matrix.mul_smul, Finset.smul_sum]; congr 1
      exact Finset.sum_congr rfl fun h _ => by rw [smul_smul]; simp
    rw [this]; ext i; fin_cases i <;> simp [three] <;> ring

theorem three_nought {X : Matrix (Fin 2) (Fin 2) ℂ} (h : Xᴴ = X) : three X = 0 ↔ ∃ c : ℝ, X = (c : ℂ) • 1 := by
  constructor
  · intro e
    refine ⟨X.trace.re / 2, all_there_is h (by rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, conj_ofReal]) ?_ (e.trans ?_)⟩
    · rw [trace_smul, trace_one]; simp
    · ext i; fin_cases i <;> simp [three]
  · rintro ⟨c, rfl⟩; ext i; fin_cases i <;> simp [three]

theorem arrow_nought (k : Alike S A) (p : V →ₗ[ℝ] ℝ) : arrow S A p = 0 ↔ NoSay S A p := three_nought (going_adj k p)

/-- **8. Three dimensions at most.** Let the rings of the least thing have a say in every direction. Then space has three dimensions or fewer. No grid is asked for and no axes, and the ways of the step may be any -/
theorem three_dimensions_at_most [FiniteDimensional ℝ V] (k : Alike S A) (say : ∀ p, p ≠ 0 → ¬ NoSay S A p) : Module.finrank ℝ V ≤ 3 := by
  have inj : Function.Injective (arrow S A) := (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun n => say p n ((arrow_nought k p).1 hp)
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at this; simpa using this

/-! ### The way round -/

/-- **the way round can't be told.** Turn every ring the other way round. Then some change of the two rings hides it: the thing goes as it went, in every direction -/
def Hidden (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∃ T : Matrix (Fin 2) (Fin 2) ℂ, Tᴴ * T = 1 ∧ ∀ p, T * (going S A p).map star * Tᴴ = going S A p

/-- to turn the rings the other way round is to put `-i` for `i` in all that a run does -/
theorem the_other_way_round {r m : ℕ} (σ : Fin m → Equiv.Perm (Fin r)) (a : Fin r) (j : Fin m) :
    (Simple.M1 σ (.inl a)).map star = Simple.M1 σ (.inl a) * Simple.M1 σ (.inl a) * Simple.M1 σ (.inl a) ∧ (Simple.M1 σ (.inr j)).map star = Simple.M1 σ (.inr j) := by
  constructor
  · rw [Simple.M1, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_map (by simp)]; congr 1; funext b; split_ifs
    · rw [I_mul_I]; simp
    · simp
  · ext b c; simp only [Simple.M1, Matrix.map_apply, of_apply]; split_ifs <;> simp

omit [DecidableEq V] in
theorem going_other (p : V →ₗ[ℝ] ℝ) : (going S A p).map star = going S (fun h => (A h).map star) p := by
  have f : (flat S A).map star = flat S fun h => (A h).map star := by ext i j; simp [flat, Matrix.sum_apply]
  ext i j
  rw [going, going, ← f]
  simp [mul_apply, Matrix.sum_apply]

theorem conj_trace (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) : (X.map star * Y.map star * Z.map star).trace = star (X * Y * Z).trace := by
  simp [trace_fin_two, mul_apply, Fin.sum_univ_two]

/-- three arrows, and which hand they make -/
theorem hidden_flat (k : Alike S A) (h : Hidden S A) (p q r : V →ₗ[ℝ] ℝ) : (of ![arrow S A p, arrow S A q, arrow S A r]).det = 0 := by
  obtain ⟨T, t, e⟩ := h
  have a := hands (going_adj k p) (going_adj k q) (going_adj k r)
  have m : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (T * X * Tᴴ) * (T * Y * Tᴴ) = T * (X * Y) * Tᴴ := fun X Y => by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Tᴴ T, t, Matrix.one_mul]
  have tr : (going S A p * going S A q * going S A r).trace = star (going S A p * going S A q * going S A r).trace := by
    conv_lhs => rw [← e p, ← e q, ← e r, m, m, trace_mul_comm, ← Matrix.mul_assoc, t, Matrix.one_mul]
    exact conj_trace _ _ _
  have im : (going S A p * going S A q * going S A r).trace.im = 0 := by
    have := congrArg Complex.im tr; simp only [RCLike.star_def, conj_im] at this; linarith
  show (of ![three _, three _, three _]).det = 0
  rw [a, im, mul_zero]

/-- a question read the other way round, and then turned half about -/
theorem ask_other (u : Fin 3 → ℝ) : ask ![0, 0, 1] * (ask u).map star * ask ![0, 0, 1] = -ask u := by
  have e : (ask u).map star = !![(u 0 : ℂ), u 1 + u 2 * I; u 1 - u 2 * I, -(u 0 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ask]
    ring
  rw [e, show ask ![0, 0, 1] = !![0, -I; I, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [ask], ask, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- **9. Where the arrows lie flat, the way round is hidden, and only there** -/
theorem hidden_iff (k : Alike S A) : Hidden S A ↔ ¬ Function.Surjective (arrow S A) := by
  constructor
  · intro h sur
    obtain ⟨p, hp⟩ := sur (Pi.single 0 1); obtain ⟨q, hq⟩ := sur (Pi.single 1 1); obtain ⟨r, hr⟩ := sur (Pi.single 2 1)
    have := hidden_flat k h p q r
    rw [hp, hq, hr, det_fin_three] at this; simp at this
  · intro ns
    have lt : LinearMap.range (arrow S A) < ⊤ := lt_top_iff_ne_top.2 fun e => ns (LinearMap.range_eq_top.1 e)
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ lt
    let m0 : Fin 3 → ℝ := fun i => f (Pi.single i 1)
    have fm : ∀ v, f v = v ⬝ᵥ m0 := fun v => by
      conv_lhs => rw [show v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have m1 : m0 ≠ 0 := fun e => f0 (LinearMap.ext fun v => by rw [fm, e, dotProduct_zero]; rfl)
    have pos : 0 < m0 ⬝ᵥ m0 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun e => m1 (dotProduct_self_eq_zero.1 e.symm)
    let m : Fin 3 → ℝ := (Real.sqrt (m0 ⬝ᵥ m0))⁻¹ • m0
    have mm : m ⬝ᵥ m = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt pos.le, inv_mul_cancel₀ pos.ne']
    have am : ∀ p, m ⬝ᵥ arrow S A p = 0 := fun p => by
      have : f (arrow S A p) = 0 := hf ⟨p, rfl⟩
      rw [fm] at this; rw [smul_dotProduct, dotProduct_comm m0 (arrow S A p), this, smul_zero]
    have sq : ask m * ask m = 1 := by
      have := ask_twice m m; rw [mm] at this
      have h2 : (2 : ℂ) • (ask m * ask m) = (2 : ℂ) • 1 := by rw [two_smul, this]; norm_num
      exact smul_right_injective _ (two_ne_zero (α := ℂ)) h2
    have aH : ∀ u, (ask u)ᴴ = ask u := fun u => by rw [ask_is, conjTranspose_sub, conjTranspose_smul, along_adj, conjTranspose_one]; simp
    let Y := ask ![0, 0, 1]
    have YY : Y * Y = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y, ask, mul_apply, Fin.sum_univ_two]
    have turnY : ∀ u, Y * (ask u).map star * Y = -ask u := fun u => ask_other u
    have form : ∀ p, ∃ c : ℝ, going S A p = (c : ℂ) • 1 + (((1 : ℝ) / 2 : ℝ) : ℂ) • ask (arrow S A p) := fun p => by
      refine ⟨(going S A p).trace.re / 2, all_there_is (going_adj k p) ?_ ?_ ?_⟩
      · rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, aH]; simp
      · rw [trace_add, trace_smul, trace_smul, trace_one, ask_trace]; simp
      · show arrow S A p = _
        ext i; fin_cases i <;> simp [three, ask]
        ring
    refine ⟨ask m * Y, ?_, fun p => ?_⟩
    · rw [conjTranspose_mul, aH, aH, Matrix.mul_assoc, ← Matrix.mul_assoc (ask m), sq, Matrix.one_mul, YY]
    · obtain ⟨c, e⟩ := form p
      have mp : (going S A p).map star = (c : ℂ) • 1 + (((1 : ℝ) / 2 : ℝ) : ℂ) • (ask (arrow S A p)).map star := by
        rw [e]; ext i j
        have o : star ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by rw [one_apply]; split_ifs <;> simp
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [star_add, star_mul', star_mul', o]; simp only [RCLike.star_def, conj_ofReal]
      have anti : ask m * ask (arrow S A p) * ask m = -ask (arrow S A p) := by
        have t := ask_twice m (arrow S A p)
        rw [am, mul_zero, ofReal_zero, zero_smul] at t
        rw [eq_neg_of_add_eq_zero_left t, Matrix.neg_mul, Matrix.mul_assoc, sq, Matrix.mul_one]
      rw [conjTranspose_mul, aH, aH, mp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one]
      have a1 : ask m * Y * (Y * ask m) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, YY, Matrix.one_mul, sq]
      have a2 : ask m * Y * (ask (arrow S A p)).map star * (Y * ask m) = ask (arrow S A p) := by
        rw [show ask m * Y * (ask (arrow S A p)).map star * (Y * ask m) = ask m * (Y * (ask (arrow S A p)).map star * Y) * ask m by simp only [Matrix.mul_assoc], turnY, Matrix.mul_neg, Matrix.neg_mul, anti, neg_neg]
      rw [a1, a2, ← e]

/-- **10. Three, and just three.** Let the rings of the least thing have a say in every direction. Then the way round that they turn shows in how it goes exactly when space has three dimensions -/
theorem the_way_round_shows_iff_three [FiniteDimensional ℝ V] (k : Alike S A) (say : ∀ p, p ≠ 0 → ¬ NoSay S A p) : ¬ Hidden S A ↔ Module.finrank ℝ V = 3 := by
  have inj : Function.Injective (arrow S A) := (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun n => say p n ((arrow_nought k p).1 hp)
  have dual : Module.finrank ℝ (V →ₗ[ℝ] ℝ) = Module.finrank ℝ V := Subspace.dual_finrank_eq
  rw [hidden_iff k, not_not]
  constructor
  · intro sur
    have a := LinearMap.finrank_le_finrank_of_injective inj
    have b := LinearMap.finrank_le_finrank_of_surjective sur
    rw [dual] at a b; simp at a b; omega
  · intro e
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [dual, e]; simp)).1 inj

/-! ### And it can be had -/

omit [Module ℝ V] in
theorem moved {M : Type*} [AddCommMonoid M] {S S' : Finset V} {F : V → M} (off : ∀ h, h ∉ S → F h = 0) (v : V) (sub : ∀ h ∈ S, h + v ∈ S') : ∑ h ∈ S', F (h - v) = ∑ h ∈ S, F h := by
  have : ∑ h ∈ S, F h = ∑ h ∈ S.image fun h => h + v, F (h - v) := by
    rw [Finset.sum_image fun a _ b _ e => add_right_cancel e]; exact Finset.sum_congr rfl fun h _ => by rw [add_sub_cancel_right]
  rw [this]
  refine (Finset.sum_subset (fun h hh => ?_) fun h _ hh => off _ fun c => hh (Finset.mem_image.2 ⟨h - v, c, sub_add_cancel h v⟩)).symm
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh; exact sub g hg

/-- a hop there and back along `v`, asked along `u`, and done after a step -/
noncomputable def thenHop (A : V → Matrix (Fin 2) (Fin 2) ℂ) (v : V) (u : Fin 3 → ℝ) (h : V) : Matrix (Fin 2) (Fin 2) ℂ := along u * A (h - v) + (1 - along u) * A (h - -v)

theorem hops_can_be_had (L : List (V × (Fin 3 → ℝ))) (unit : ∀ x ∈ L, x.2 ⬝ᵥ x.2 = 1) :
    ∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ flat S A = 1 ∧ ∀ p, going S A p = (L.map fun x => ((p x.1 : ℝ) : ℂ) • ask x.2).sum := by
  induction L with
  | nil =>
    refine ⟨{0}, fun h => if h = 0 then 1 else 0, ⟨fun h hh => if_neg (by simpa using hh), keeps_iff.2 fun g => ?_⟩, by simp [flat], fun p => by simp [going]⟩
    rw [Finset.sum_singleton]; simp only [if_true, conjTranspose_one, zero_add, Matrix.one_mul]
  | cons x L ih =>
    obtain ⟨S, A, k, fl, go⟩ := ih fun y hy => unit y (List.mem_cons_of_mem _ hy)
    obtain ⟨v, u⟩ := x
    have uu : u ⬝ᵥ u = 1 := unit (v, u) List.mem_cons_self
    have PP := along_twice uu
    have PQ : along u * (1 - along u) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, PP, sub_self]
    have QP : (1 - along u) * along u = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, PP, sub_self]
    have QQ : (1 - along u) * (1 - along u) = 1 - along u := by rw [Matrix.sub_mul, PQ, sub_zero, Matrix.one_mul]
    have QH : (1 - along u)ᴴ = 1 - along u := by rw [conjTranspose_sub, conjTranspose_one, along_adj]
    let S' := (S.image fun h => h + v) ∪ S.image fun h => h + -v
    have s1 : ∀ h ∈ S, h + v ∈ S' := fun h hh => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh)
    have s2 : ∀ h ∈ S, h + -v ∈ S' := fun h hh => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh)
    have both : ∀ (F G : V → Matrix (Fin 2) (Fin 2) ℂ), (∀ h, h ∉ S → F h = 0) → (∀ h, h ∉ S → G h = 0) → ∑ h ∈ S', (F (h - v) + G (h - -v)) = ∑ h ∈ S, F h + ∑ h ∈ S, G h := fun F G hF hG => by
      rw [Finset.sum_add_distrib, moved hF v s1, moved hG (-v) s2]
    have fl' : flat S' (thenHop A v u) = 1 := by
      have := both (fun h => along u * A h) (fun h => (1 - along u) * A h) (fun h hh => by simp only [k.ways h hh, mul_zero]) fun h hh => by simp only [k.ways h hh, mul_zero]
      rw [flat]; refine this.trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]; exact fl
    refine ⟨S', thenHop A v u, ⟨fun h hh => ?_, keeps_iff.2 fun g => ?_⟩, fl', fun p => ?_⟩
    · have h1 : h - v ∉ S := fun c => hh (by have := s1 _ c; rwa [sub_add_cancel] at this)
      have h2 : h - -v ∉ S := fun c => hh (by have := s2 _ c; rwa [sub_add_cancel] at this)
      rw [thenHop, k.ways _ h1, k.ways _ h2, mul_zero, mul_zero, add_zero]
    · have e : ∀ h, (thenHop A v u h)ᴴ * thenHop A v u (h + g) = (fun x => (A x)ᴴ * along u * A (x + g)) (h - v) + (fun x => (A x)ᴴ * (1 - along u) * A (x + g)) (h - -v) := fun h => by
        have c1 : ∀ B C : Matrix (Fin 2) (Fin 2) ℂ, Bᴴ * along u * (along u * C) = Bᴴ * along u * C := fun B C => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (along u), PP, ← Matrix.mul_assoc]
        have c2 : ∀ B C : Matrix (Fin 2) (Fin 2) ℂ, Bᴴ * along u * ((1 - along u) * C) = 0 := fun B C => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (along u), PQ, Matrix.zero_mul, Matrix.mul_zero]
        have c3 : ∀ B C : Matrix (Fin 2) (Fin 2) ℂ, Bᴴ * (1 - along u) * (along u * C) = 0 := fun B C => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - along u), QP, Matrix.zero_mul, Matrix.mul_zero]
        have c4 : ∀ B C : Matrix (Fin 2) (Fin 2) ℂ, Bᴴ * (1 - along u) * ((1 - along u) * C) = Bᴴ * (1 - along u) * C := fun B C => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - along u), QQ, ← Matrix.mul_assoc]
        rw [thenHop, thenHop, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, along_adj, QH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, c1, c2, c3, c4, add_zero, zero_add]
        dsimp only
        rw [show h + g - v = h - v + g by abel, show h + g - -v = h - -v + g by abel]
      rw [Finset.sum_congr rfl fun h _ => e h, both (fun x => (A x)ᴴ * along u * A (x + g)) (fun x => (A x)ᴴ * (1 - along u) * A (x + g)) (fun h hh => by rw [k.ways h hh, conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]) fun h hh => by rw [k.ways h hh, conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul], ← Finset.sum_add_distrib, ← k.table g]
      exact Finset.sum_congr rfl fun x _ => by rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    · have g1 : ∀ (S : Finset V) (B : V → Matrix (Fin 2) (Fin 2) ℂ), flat S B = 1 → going S B p = ∑ h ∈ S, ((p h : ℝ) : ℂ) • B h := fun S B h => by rw [going, h, conjTranspose_one, Matrix.one_mul]
      rw [g1 _ _ fl', List.map_cons, List.sum_cons, ← go p, g1 _ _ fl]
      have e : ∀ h, ((p h : ℝ) : ℂ) • thenHop A v u h = (fun x => ((p (x + v) : ℝ) : ℂ) • (along u * A x)) (h - v) + (fun x => ((p (x + -v) : ℝ) : ℂ) • ((1 - along u) * A x)) (h - -v) := fun h => by
        dsimp only; rw [sub_add_cancel, sub_add_cancel, thenHop, smul_add]
      rw [Finset.sum_congr rfl fun h _ => e h, both (fun x => ((p (x + v) : ℝ) : ℂ) • (along u * A x)) (fun x => ((p (x + -v) : ℝ) : ℂ) • ((1 - along u) * A x)) (fun h hh => by rw [k.ways h hh, Matrix.mul_zero, smul_zero]) fun h hh => by rw [k.ways h hh, Matrix.mul_zero, smul_zero], ← Finset.sum_add_distrib]
      have f : ∀ x, ((p (x + v) : ℝ) : ℂ) • (along u * A x) + ((p (x + -v) : ℝ) : ℂ) • ((1 - along u) * A x) = (((p v : ℝ) : ℂ) • ask u) * A x + ((p x : ℝ) : ℂ) • A x := fun x => by
        rw [map_add, map_add, map_neg, ask_is]; push_cast
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
        module
      rw [Finset.sum_congr rfl fun x _ => f x, Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ h ∈ S, A h = 1 from fl, Matrix.mul_one]

/-- **two are enough.** Along any way there is a thing of two rings to a place that goes this way or that -/
theorem two_are_enough {v : V} (v0 : v ≠ 0) : ∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ ∃ h h', h ≠ h' ∧ A h ≠ 0 ∧ A h' ≠ 0 := by
  obtain ⟨S, A, k, -, go⟩ := hops_can_be_had [(v, ![1, 0, 0])] (by simp)
  refine ⟨S, A, k, ?_⟩
  by_contra c; push Not at c
  have one : ∃ h, ∀ h', h' ≠ h → A h' = 0 := by
    by_cases z : ∃ h, A h ≠ 0
    · obtain ⟨h, hh⟩ := z; exact ⟨h, fun h' ne => c h h' ne.symm hh⟩
    · push Not at z; exact ⟨0, fun h' _ => z h'⟩
  obtain ⟨h, one⟩ := one
  obtain ⟨p, hp⟩ : ∃ p : V →ₗ[ℝ] ℝ, p v ≠ 0 := by
    by_contra n; push Not at n; exact v0 ((Module.forall_dual_apply_eq_zero_iff ℝ v).1 n)
  have e := (all_one_way k one p).symm.trans (go p)
  have e0 := congrFun (congrFun e 0) 0; have e1 := congrFun (congrFun e 1) 1
  simp [ask] at e0 e1
  have e1 : p h = -p v := by exact_mod_cast e1
  exact hp (by linarith)

/-- **11. In a space of up to three dimensions such a step can be had, and in no other** -/
theorem a_say_in_every_direction_iff [FiniteDimensional ℝ V] : (∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ ∀ p, p ≠ 0 → ¬ NoSay S A p) ↔ Module.finrank ℝ V ≤ 3 := by
  refine ⟨fun ⟨_, _, k, say⟩ => three_dimensions_at_most k say, fun le => ?_⟩
  let b := Module.finBasis ℝ V
  let q : Fin (Module.finrank ℝ V) → Fin 3 → ℝ := fun a => Pi.single (Fin.castLE le a) 1
  obtain ⟨S, A, k, -, go⟩ := hops_can_be_had (List.ofFn fun a => (b a, q a)) fun x hx => by
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hx; simp [q]
  refine ⟨S, A, k, fun p p0 no => p0 (b.ext fun a => ?_)⟩
  have z := (arrow_nought k p).2 no
  have ar : arrow S A p = ∑ a, (2 * p (b a)) • q a := by
    show three (going S A p) = _
    rw [go, List.map_ofFn, List.sum_ofFn]
    have t : ∀ (f : Fin (Module.finrank ℝ V) → ℝ), three (∑ a, ((f a : ℝ) : ℂ) • ask (q a)) = ∑ a, (2 * f a) • q a := fun f => by
      have : ∑ a, ((f a : ℝ) : ℂ) • ask (q a) = ask (∑ a, f a • q a) := by
        let A' : (Fin 3 → ℝ) →+ Matrix (Fin 2) (Fin 2) ℂ := ⟨⟨ask, ask_zero⟩, ask_add⟩
        have := map_sum A' (fun a => f a • q a) Finset.univ
        exact (Finset.sum_congr rfl fun a _ => (ask_smul _ _).symm).trans this.symm
      have h2 : ∀ u, three (ask u) = (2 : ℝ) • u := fun u => by ext i; fin_cases i <;> (simp [three, ask]; try ring)
      rw [this, h2, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]
    exact t fun a => p (b a)
  have := congrFun (ar.symm.trans z) (Fin.castLE le a)
  rw [Finset.sum_apply, Finset.sum_eq_single a (fun c _ h => ?_) (by simp)] at this
  · simpa [q] using this
  · simp only [Pi.smul_apply, q, smul_eq_mul]
    rw [Pi.single_eq_of_ne fun e => h (Fin.castLE_injective le e).symm, mul_zero]

/-- **12. Why three dimensions.** In which spaces can the least thing have a say in every direction, and show in how it goes which way round its rings turn? In those of three dimensions, and in no other -/
theorem why_three [FiniteDimensional ℝ V] : (∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ (∀ p, p ≠ 0 → ¬ NoSay S A p) ∧ ¬ Hidden S A) ↔ Module.finrank ℝ V = 3 := by
  constructor
  · rintro ⟨S, A, k, say, sh⟩; exact (the_way_round_shows_iff_three k say).1 sh
  · intro e
    obtain ⟨S, A, k, say⟩ := a_say_in_every_direction_iff.2 e.le
    exact ⟨S, A, k, say, (the_way_round_shows_iff_three k say).2 e⟩

end space

end Minimal.Goes
#print axioms Minimal.Goes.its_rings_decide
#print axioms Minimal.Goes.one_ring_has_no_say
#print axioms Minimal.Goes.two_rings_at_least
#print axioms Minimal.Goes.a_run_can_be_undone
#print axioms Minimal.Goes.keeps_iff
#print axioms Minimal.Goes.one_ring_is_carried
#print axioms Minimal.Goes.this_way_or_that_takes_two
#print axioms Minimal.Goes.which_way
#print axioms Minimal.Goes.there_and_back
#print axioms Minimal.Goes.flat_undone
#print axioms Minimal.Goes.going_adj
#print axioms Minimal.Goes.a_long_wave
#print axioms Minimal.Goes.three_dimensions_at_most
#print axioms Minimal.Goes.the_other_way_round
#print axioms Minimal.Goes.going_other
#print axioms Minimal.Goes.hidden_iff
#print axioms Minimal.Goes.the_way_round_shows_iff_three
#print axioms Minimal.Goes.hops_can_be_had
#print axioms Minimal.Goes.a_say_in_every_direction_iff
#print axioms Minimal.Goes.why_three
#print axioms Minimal.Goes.round_a_ring_one_ring_can
#print axioms Minimal.Goes.going_there_and_back
#print axioms Minimal.Goes.all_one_way
#print axioms Minimal.Goes.two_are_enough
