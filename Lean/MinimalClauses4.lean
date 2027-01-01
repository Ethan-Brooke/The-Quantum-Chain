/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalClauses3

/-!
**The chain's K4 clause by clause, on the minimal page.** The names of the clauses are the chain's own, and none is left out.
-/

set_option autoImplicit false

open Matrix hiding vec
open Complex Filter Topology
open scoped ComplexOrder Kronecker

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self cut cut_near root size_nonneg size_zero sum_of_units)

variable [Movers] {k m n : ℕ}

/-! ## The chain's K4 -/

theorem beside_lists_first {S : Merged m} {Z : Merged (m * n)} (h : List.Forall₂ (AtFirst n) S Z) : mat Z = beside (mat S) 1 := by
  induction h with
  | nil => simp [mat, beside_zero_left]
  | cons e _ ih => rw [mat_cons, mat_cons, ih, (at_first_iff _ _).mp e, beside_add_left]

theorem beside_lists_second {S : Merged n} {Z : Merged (m * n)} (h : List.Forall₂ (AtSecond m) S Z) : mat Z = beside 1 (mat S) := by
  induction h with
  | nil => simp [mat, beside_zero_right]
  | cons e _ ih => rw [mat_cons, mat_cons, ih, (at_second_iff _ _).mp e, beside_add_right]

theorem beside_first_inj (hn : 1 ≤ n) {X Y : Matrix (Fin m) (Fin m) ℂ} (h : beside X (1 : Matrix (Fin n) (Fin n) ℂ) = beside Y 1) : X = Y := by
  ext a b; have := congrFun (congrFun h (finProdFinEquiv (a, ⟨0, by omega⟩))) (finProdFinEquiv (b, ⟨0, by omega⟩)); simpa [beside] using this

theorem beside_second_inj (hm : 1 ≤ m) {X Y : Matrix (Fin n) (Fin n) ℂ} (h : beside (1 : Matrix (Fin m) (Fin m) ℂ) X = beside 1 Y) : X = Y := by
  ext a b; have := congrFun (congrFun h (finProdFinEquiv (⟨0, by omega⟩, a))) (finProdFinEquiv (⟨0, by omega⟩, b)); simpa [beside] using this

/-- **the chain's K4,** clause by clause, for two members of one ring or more -/
structure Clauses4 (m n : ℕ) : Prop where
  /-- any two readings are a pair of the two together, and any run of either member is there -/
  there : (∀ (x : Reading m) (y : Reading n), ∃ P : Page (m * n), P.book = ∅ ∧ P.reads = pair x y) ∧ (∀ u : Run m, ∃ U : Run (m * n), AtFirst n u U) ∧ ∀ v : Run n, ∃ V : Run (m * n), AtSecond m v V
  /-- a run is at one member exactly when its matrix is that member's beside one -/
  is_beside_one : (∀ (u : Run m) (U : Run (m * n)), AtFirst n u U ↔ mat1 U = beside (mat1 u) 1) ∧ ∀ (v : Run n) (V : Run (m * n)), AtSecond m v V ↔ mat1 V = beside 1 (mat1 v)
  /-- runs of one member are told apart on the two together exactly when they are told apart on the member -/
  told_as_alone : (∀ (S S' : Merged m) (Z Z' : Merged (m * n)), List.Forall₂ (AtFirst n) S Z → List.Forall₂ (AtFirst n) S' Z' → (Same S S' ↔ Same Z Z')) ∧
    ∀ (S S' : Merged n) (Z Z' : Merged (m * n)), List.Forall₂ (AtSecond m) S Z → List.Forall₂ (AtSecond m) S' Z' → (Same S S' ↔ Same Z Z')
  /-- taking back, doing nothing and the common knock are the same things for the member and for the two together -/
  taken_back : (∀ (u : Run m) (U : Run (m * n)), AtFirst n u U → AtFirst n (goBack u) (goBack U)) ∧ ∀ (v : Run n) (V : Run (m * n)), AtSecond m v V → AtSecond m (goBack v) (goBack V)
  nothing_is_nothing : AtFirst n ([] : Run m) [] ∧ AtSecond m ([] : Run n) []
  one_knock : AtFirst n (knock m) (knock (m * n)) ∧ AtSecond m (knock n) (knock (m * n))
  /-- the two members' runs go in either order, whatever is read, a pair or not -/
  either_order : ∀ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U → AtSecond m v V → ∀ z : Reading (m * n), run U (run V z) = run V (run U z)
  /-- merged, one after another, they are everything that is done on the two together, and four times any whole numbers are so many of them -/
  everything : Algebra.adjoin ℝ ({M | ∃ (u : Run m) (U : Run (m * n)), AtFirst n u U ∧ mat1 U = M} ∪ {M | ∃ (v : Run n) (V : Run (m * n)), AtSecond m v V ∧ mat1 V = M}) = ⊤ ∧
    ∀ Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt, ∃ S : Merged (m * n), (∀ s ∈ S, ∃ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U ∧ AtSecond m v V ∧ s = V ++ U) ∧ mat S = (4 : ℂ) • Z.map GaussianInt.toComplex
  /-- a trial with both members' runs, and any run after, goes in either order, draws the same outputs, for the same bill. There is room for it and for what follows -/
  one_bill : ∀ (u : Run m) (v : Run n) (U V w : Run (m * n)), AtFirst n u U → AtSecond m v V → ∀ P : Page (m * n), P.book = ∅ →
    Goes (trial (V ++ U ++ w)) P ∧ Goes (trial (U ++ V ++ w)) P ∧ (left (trial (V ++ U ++ w)) P).book = (left (trial (U ++ V ++ w)) P).book ∧ ∀ w', (left (trial (U ++ V ++ w) ++ w') P).book.card ≤ 2 * (m * n)
  /-- a question of one member, asked of pairs, has the share it has of that member alone -/
  as_if_alone : (∀ (L : ℕ) (F : Fam m) (G : Fam n), num G ≠ 0 → ∀ (S : Merged m) (Z : Merged (m * n)), List.Forall₂ (AtFirst n) S Z → oneShare L Z (pairs F G) = oneShare L S F) ∧
    ∀ (L : ℕ) (F : Fam m) (G : Fam n), num F ≠ 0 → ∀ (S : Merged n) (Z : Merged (m * n)), List.Forall₂ (AtSecond m) S Z → oneShare L Z (pairs F G) = oneShare L S G
  /-- and nothing the other member does changes it, whatever the two hold together -/
  no_word_across : (∀ (L : ℕ) (Q : Fam (m * n)) (v : Run n) (V : Run (m * n)) (S : Merged m) (Z : Merged (m * n)), AtSecond m v V → List.Forall₂ (AtFirst (m := m) n) S Z → oneShare L Z (after [V] Q) = oneShare L Z Q) ∧
    ∀ (L : ℕ) (Q : Fam (m * n)) (u : Run m) (U : Run (m * n)) (S : Merged n) (Z : Merged (m * n)), AtFirst n u U → List.Forall₂ (AtSecond (n := n) m) S Z → oneShare L Z (after [U] Q) = oneShare L Z Q

theorem same_after (L : ℕ) (Q : Fam (m * n)) (U : Run (m * n)) (Z : Merged (m * n)) (h : (mat1 U)ᴴ * mat Z * mat1 U = mat Z) : oneShare L Z (after [U] Q) = oneShare L Z Q := by
  have u := mat1_unitary U
  have key : ∀ M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ, (mat1 U)ᴴ * M * mat1 U = M → form (num (after [U] Q)) (num (after [U] Q)) M = form (num Q) (num Q) M := fun M hM => by
    rw [form, form, num_after, mat_single, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hM]
  rw [oneShare, oneShare, scores_form, scores_form, scores_form, scores_form, mat_append, mat_append, mat_nothings, key, key]
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, u]
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, u, h]

theorem num_pairs_ne {F : Fam m} {G : Fam n} (hF : num F ≠ 0) (hG : num G ≠ 0) : num (pairs F G) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hF; obtain ⟨j, hj⟩ := Function.ne_iff.mp hG
  exact Function.ne_iff.mpr ⟨finProdFinEquiv (i, j), by rw [num_pairs]; simp only [Equiv.symm_apply_apply]; exact div_ne_zero (mul_ne_zero hi hj) one_add_I⟩

theorem pair_read (F : Fam m) (G : Fam n) (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    star (num (pairs F G)) ⬝ᵥ beside X Y *ᵥ num (pairs F G) = (1 / 2 : ℂ) * ((star (num F) ⬝ᵥ X *ᵥ num F) * (star (num G) ⬝ᵥ Y *ᵥ num G)) := by
  have e : num (pairs F G) = fun a => num F (finProdFinEquiv.symm a).1 * ((1 + I)⁻¹ * num G (finProdFinEquiv.symm a).2) := by funext a; rw [num_pairs]; ring
  have h3 : star ((1 + I : ℂ)⁻¹) * (1 + I)⁻¹ = 1 / 2 := by
    rw [star_inv₀, ← mul_inv, star_two]; norm_num
  rw [e, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Pi.star_apply, Equiv.symm_apply_apply, beside_mulVec _ _ (num F) (fun j => (1 + I)⁻¹ * num G j)]
  have s : Y *ᵥ (fun j => (1 + I)⁻¹ * num G j) = (1 + I)⁻¹ • (Y *ᵥ num G) := by rw [← mulVec_smul]; rfl
  simp only [s, Pi.smul_apply, smul_eq_mul]
  rw [show star (num F) ⬝ᵥ X *ᵥ num F = ∑ i, star (num F i) * (X *ᵥ num F) i from rfl, show star (num G) ⬝ᵥ Y *ᵥ num G = ∑ j, star (num G j) * (Y *ᵥ num G) j from rfl, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h3, star_mul', star_mul']; ring

/-- a share asked of pairs at one member is that member's -/
theorem alone_share {L : ℕ} (hL : 1 ≤ L) (F : Fam m) (G : Fam n) (hF : num F ≠ 0) (hG : num G ≠ 0) (Z : Merged (m * n)) (t : ℝ) (s : ℝ) (hs : 0 < s)
    (one : star (num (pairs F G)) ⬝ᵥ num (pairs F G) = ((s : ℝ) : ℂ)) (rd : (star (num (pairs F G)) ⬝ᵥ mat Z *ᵥ num (pairs F G)).re = s * t) :
    oneShare L Z (pairs F G) = 1 / 2 + t / (2 * L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [oneShare_eq L hL _ (num_pairs_ne hF hG), stateOf, effect_read, one, ofReal_re, rd]; field_simp

theorem one_share_is {L : ℕ} (hL : 1 ≤ L) (F : Fam n) (hF : num F ≠ 0) (S : Merged n) :
    oneShare L S F = 1 / 2 + ((star (num F) ⬝ᵥ mat S *ᵥ num F).re / (star (num F) ⬝ᵥ num F).re) / (2 * L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have := size_pos hF
  rw [oneShare_eq L hL _ hF, stateOf, effect_read]; field_simp

/-- a share out of nothing is nought, on any page -/
theorem no_share {L : ℕ} {F : Fam n} (h : L = 0 ∨ num F = 0) (S : Merged n) : oneShare L S F = 0 := by
  have : (scores F (List.replicate L [] ++ List.replicate L []) F : ℝ) = 0 := by
    rw [scores_form, form, mat_append, mat_nothings]
    rcases h with h | h
    · simp [h]
    · simp [h]
  rw [oneShare, this, div_zero]

theorem size_real (F : Fam n) : star (num F) ⬝ᵥ num F = (((star (num F) ⬝ᵥ num F).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [dotProduct, mul_comm])

/-- **the members' own runs are everything,** one after another and merged: they generate every matrix, and four times any whole numbers are so many of them -/
theorem everything (m n : ℕ) :
    Algebra.adjoin ℝ ({M | ∃ (u : Run m) (U : Run (m * n)), AtFirst n u U ∧ mat1 U = M} ∪ {M | ∃ (v : Run n) (V : Run (m * n)), AtSecond m v V ∧ mat1 V = M}) = ⊤ ∧
    ∀ Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt, ∃ S : Merged (m * n), (∀ s ∈ S, ∃ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U ∧ AtSecond m v V ∧ s = (V ++ U)) ∧
      mat S = (4 : ℂ) • Z.map GaussianInt.toComplex := by
  choose f hf using first_is_there (m := m) n; choose s hs using second_is_there (n := n) m
  have hf' := fun u => (at_first_iff _ _).mp (hf u); have hs' := fun v => (at_second_iff _ _).mp (hs v)
  have four : ∀ Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt, ∃ S : Merged (m * n), (∀ s ∈ S, ∃ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U ∧ AtSecond m v V ∧ s = (V ++ U)) ∧
      mat S = (4 : ℂ) • Z.map GaussianInt.toComplex := by
    let D : AddSubmonoid (Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :=
      { carrier := {M | ∃ S : Merged (m * n), (∀ s ∈ S, ∃ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U ∧ AtSecond m v V ∧ s = (V ++ U)) ∧ mat S = (4 : ℂ) • M}
        zero_mem' := ⟨[], by simp, by simp [mat]⟩
        add_mem' := by
          rintro _ _ ⟨S, a, e⟩ ⟨S', a', e'⟩
          exact ⟨S ++ S', fun s hs => (List.mem_append.mp hs).elim (a s) (a' s), by rw [mat_append, e, e', smul_add]⟩ }
    have prod : ∀ (S : Merged m) (S' : Merged n), mat (S.flatMap fun u => S'.map fun v => ((s v) ++ (f u))) = beside (mat S) (mat S') := fun S S' => by
      have one : ∀ u, mat (S'.map fun v => ((s v) ++ (f u))) = beside (mat1 u) (mat S') := fun u => by
        induction S' with
        | nil => simp [mat, beside_zero_right]
        | cons v S' ih => rw [List.map_cons, mat_cons, ih, mat_cons, beside_add_right, mat1_append, hf', hs', beside_mul, Matrix.mul_one, Matrix.one_mul]
      induction S with
      | nil => simp [mat, beside_zero_left]
      | cons u S ih => rw [List.flatMap_cons, mat_append, one, ih, mat_cons, beside_add_left]
    have units : ∀ (a c : Fin (m * n)) (z : GaussianInt), single a c (z : ℂ) ∈ D := fun a c z => by
      obtain ⟨S, hS⟩ := every_doubled (single (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm c).1 z)
      obtain ⟨S', hS'⟩ := every_doubled (single (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm c).2 1)
      refine ⟨S.flatMap fun u => S'.map fun v => ((s v) ++ (f u)), fun x hx => ?_, ?_⟩
      · obtain ⟨u, -, hx⟩ := List.mem_flatMap.mp hx; obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact ⟨u, v, f u, s v, hf u, hs v, rfl⟩
      · have m1 : ∀ {g : ℕ} (i j : Fin g) (w : GaussianInt), (single i j w).map GaussianInt.toComplex = single i j (w : ℂ) := fun i j w => by
          ext x y; rw [map_apply, single_apply, single_apply]; split <;> simp
        rw [prod, hS, hS', beside_smul, show (2 : ℂ) * 2 = 4 by norm_num, m1, m1, beside, single_kronecker_single]; congr 1
        ext x y
        simp only [submatrix_apply, single_apply, Prod.mk.eta, EmbeddingLike.apply_eq_iff_eq]
        split <;> simp
    intro Z
    have : Z.map GaussianInt.toComplex ∈ D := by
      rw [matrix_eq_sum_single (Z.map GaussianInt.toComplex)]
      exact D.sum_mem fun a _ => D.sum_mem fun c _ => units a c (Z a c)
    exact this
  refine ⟨?_, four⟩
  rw [eq_top_iff]; rintro M -
  set G := Algebra.adjoin ℝ ({M | ∃ (u : Run m) (U : Run (m * n)), AtFirst n u U ∧ mat1 U = M} ∪ {M | ∃ (v : Run n) (V : Run (m * n)), AtSecond m v V ∧ mat1 V = M}) with hG
  have lists : ∀ S : Merged (m * n), (∀ s ∈ S, ∃ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U ∧ AtSecond m v V ∧ s = (V ++ U)) → mat S ∈ G := fun S hS => by
    induction S with
    | nil => rw [mat_nil]; exact G.zero_mem
    | cons w S ih =>
      rw [mat_cons]
      refine G.add_mem ?_ (ih fun x hx => hS x (by simp [hx]))
      obtain ⟨u, v, U, V, hU, hV, rfl⟩ := hS w (by simp)
      rw [mat1_append]
      exact G.mul_mem (Algebra.subset_adjoin (Or.inl ⟨u, U, hU, rfl⟩)) (Algebra.subset_adjoin (Or.inr ⟨v, V, hV, rfl⟩))
  have unit : ∀ a c (z : GaussianInt), single a c (z : ℂ) ∈ G := fun a c z => by
    obtain ⟨S, hS, e⟩ := four (single a c z)
    have : single a c (z : ℂ) = (1 / 4 : ℝ) • mat S := by
      rw [e]; ext x y; rw [Matrix.smul_apply, Matrix.smul_apply, map_apply, single_apply, single_apply]; split <;> simp
    rw [this]; exact G.smul_mem (lists S hS) _
  rw [matrix_eq_sum_single M]
  refine G.sum_mem fun r _ => G.sum_mem fun c _ => ?_
  have e : single r c (M r c) = (M r c).re • single r c (((1 : GaussianInt)) : ℂ) + (M r c).im • single r c (((⟨0, 1⟩ : GaussianInt)) : ℂ) := by
    ext a b; rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, single_apply, single_apply, single_apply]
    split
    · simp [GaussianInt.toComplex_def, re_add_im]
    · simp
  rw [e]; exact G.add_mem (G.smul_mem (unit _ _ _) _) (G.smul_mem (unit _ _ _) _)

theorem clauses4 (hm : 1 ≤ m) (hn : 1 ≤ n) : Clauses4 m n := by
  have order : ∀ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U → AtSecond m v V → ∀ z : Reading (m * n), run U (run V z) = run V (run U z) := fun u v U V hU hV z =>
    vec_injective (by
      rw [vec_run, vec_run, vec_run, vec_run, mulVec_mulVec, mulVec_mulVec, (at_first_iff u U).mp hU, (at_second_iff v V).mp hV, beside_mul, beside_mul]; simp)
  refine
    { there := ⟨fun x y => ⟨blank (pair x y), rfl, blank_reads _⟩, first_is_there n, second_is_there m⟩
      is_beside_one := ⟨at_first_iff, at_second_iff⟩
      told_as_alone := ⟨fun S S' Z Z' h h' => ?_, fun S S' Z Z' h h' => ?_⟩
      taken_back := ⟨fun u U hU => ?_, fun v V hV => ?_⟩
      nothing_is_nothing := ⟨fun x y => rfl, fun x y => rfl⟩
      one_knock := one_knock m n
      either_order := order
      everything := everything m n
      one_bill := fun u v U V w hU hV P hP => by
        obtain ⟨a, b, -⟩ := trial_does (V ++ U ++ w) P hP; obtain ⟨c, d, -⟩ := trial_does (U ++ V ++ w) P hP
        exact ⟨a, c, by rw [b, d, run_append, run_append, run_append, run_append, order u v U V hU hV], fun w' => there_is_room _ P⟩
      as_if_alone := ⟨fun L F G hG S Z hZ => ?_, fun L F G hF S Z hZ => ?_⟩
      no_word_across := ⟨fun L Q v V S Z hV hZ => ?_, fun L Q u U S Z hU hZ => ?_⟩ }
  · rw [same_iff, same_iff, beside_lists_first h, beside_lists_first h']; exact ⟨fun e => by rw [e], beside_first_inj hn⟩
  · rw [same_iff, same_iff, beside_lists_second h, beside_lists_second h']; exact ⟨fun e => by rw [e], beside_second_inj hm⟩
  · rw [at_first_iff] at hU ⊢; rw [goBack_is, goBack_is, hU, beside_star, conjTranspose_one]
  · rw [at_second_iff] at hV ⊢; rw [goBack_is, goBack_is, hV, beside_star, conjTranspose_one]
  · by_cases h0 : L = 0 ∨ num F = 0
    · have : L = 0 ∨ num (pairs F G) = 0 := h0.imp id fun e => by funext a; rw [num_pairs, e]; simp
      rw [no_share h0, no_share this]
    push Not at h0; have hL : 1 ≤ L := by omega
    have hF := h0.2
    have sF := size_pos hF; have sG := size_pos hG
    have a := pair_read F G (mat S) 1; have c := pair_read F G 1 1
    rw [beside_one, one_mulVec, one_mulVec, one_mulVec, size_real F, size_real G, ← ofReal_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul] at c
    rw [one_share_is hL F hF S]
    refine alone_share hL F G hF hG Z _ _ (by positivity) c ?_
    rw [beside_lists_first hZ, a, one_mulVec, size_real G, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, re_mul_ofReal]; simp only [ofReal_re]; field_simp
  · by_cases h0 : L = 0 ∨ num G = 0
    · have : L = 0 ∨ num (pairs F G) = 0 := h0.imp id fun e => by funext a; rw [num_pairs, e]; simp
      rw [no_share h0, no_share this]
    push Not at h0; have hL : 1 ≤ L := by omega
    have hG := h0.2
    have sF := size_pos hF; have sG := size_pos hG
    have a := pair_read F G 1 (mat S); have c := pair_read F G 1 1
    rw [beside_one, one_mulVec, one_mulVec, one_mulVec, size_real F, size_real G, ← ofReal_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul] at c
    rw [one_share_is hL G hG S]
    refine alone_share hL F G hF hG Z _ _ (by positivity) c ?_
    rw [beside_lists_second hZ, a, one_mulVec, size_real F, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, re_ofReal_mul]; simp only [ofReal_re]; field_simp
  · refine same_after L Q V Z ?_
    have u := mat1_unitary v
    rw [beside_lists_first hZ, (at_second_iff v V).mp hV, beside_star, beside_mul, beside_mul]; simp [u]
  · refine same_after L Q U Z ?_
    have u' := mat1_unitary u
    rw [beside_lists_second hZ, (at_first_iff u U).mp hU, beside_star, beside_mul, beside_mul]; simp [u']

end Minimal.Stages
#print axioms Minimal.Stages.clauses4
