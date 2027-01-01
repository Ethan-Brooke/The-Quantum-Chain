/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NoLoss

/-!
**Four things that were assumed, from less.**
1. With no new record, the same process takes place whatever the page reads. So the model makes no choice without a record; and in any world that can be gone back along, what chose leaves a trace.
2. If a choice that is brought back can't be told from no choice, then only differences of bills can be seen.
3. Finding which strips: if it leaves alone what leaves the groups alone, and says only what is there, then it keeps what is on the strips found and drops the rest.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal
variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-! ## 1. No choice without a trace -/

/-- with a book that stays, a step or a mover carries no two ways of standing to one -/
theorem no_two_to_one (s : Simple.Step (n + 1) m) (B : Finset (Output n)) : Function.Injective fun x : Simple.Bits (n + 1) => (cross σ (.hold s) ⟨x, B⟩).ring := fun x y e => by
  have e' : (cross σ (.hold s) ⟨x, B⟩).ring = (cross σ (.hold s) ⟨y, B⟩).ring := e
  by_cases q : Stopped σ B (.hold s)
  · have f : ∀ x, cross σ (.hold s) ⟨x, B⟩ = held (.hold s) ⟨x, B⟩ := fun x => if_pos q
    have h : held (.hold s : Line n m) ⟨x, B⟩ = held (.hold s) ⟨y, B⟩ := Page.ext (by rw [← f, ← f]; exact e') (by rw [held_book, held_book])
    have := congrArg (held (.hold s : Line n m)) h; rw [held_twice, held_twice] at this; exact congrArg Page.ring this
  · have f : ∀ x, cross σ (.hold s) ⟨x, B⟩ = ⟨Simple.step σ s x, B⟩ := fun x => if_neg q
    rw [f, f] at e'; obtain ⟨k, hk⟩ := a_step_comes_home σ s
    rw [← hk x, ← hk y]; exact congrArg _ e'

/-- **With no new record there is no choice.** What a list of lines does to the strips is fixed by the list and by the records that stand already, and it can be undone. It does not go by how anything reads -/
theorem no_record_no_choice (w : List (Line n m)) (B : Finset (Output n)) : ∃ g : Equiv.Perm (Simple.Bits (n + 1)), ∀ P : Page n, P.book = B → (run σ w P).book = B → (run σ w P).ring = g P.ring := by
  induction w with
  | nil => exact ⟨1, fun P _ _ => rfl⟩
  | cons ℓ w ih =>
    obtain ⟨g, hg⟩ := ih
    have stay : ∀ P : Page n, P.book = B → (run σ (ℓ :: w) P).book = B → (cross σ ℓ P).book = B := fun P b h =>
      (Finset.Subset.antisymm (by rw [b, ← h]; exact the_book_only_grows σ w _) (book_cross σ ℓ P)).trans b
    cases ℓ with
    | hold s =>
      refine ⟨(Equiv.ofBijective _ ⟨no_two_to_one σ s B, Finite.injective_iff_surjective.1 (no_two_to_one σ s B)⟩).trans g, fun P b h => ?_⟩
      rw [run_cons, hg _ (stay P b h) h]; subst b; rfl
    | record o =>
      refine ⟨g, fun P b h => ?_⟩
      rw [run_cons, hg _ (stay P b h) h, cross, if_neg (by simp [Stopped])]; split_ifs <;> rfl

/-- **What chose leaves a trace.** Let what happens to the chooser and the thing together lose nothing. Set at `z₁` the chooser has the first done, and set at `z₂` the second. Then how it all stands afterwards says which was done; and where the thing comes out the same, the chooser does not -/
theorem what_chose_leaves_a_trace {Z X : Type} (f : Z × X → Z × X) (lost : Function.Injective f) {z₁ z₂ : Z} (ne : z₁ ≠ z₂) :
    (∃ t : Z × X → Bool, ∀ x, t (f (z₁, x)) = true ∧ t (f (z₂, x)) = false) ∧ ∀ x x', (f (z₁, x)).2 = (f (z₂, x')).2 → (f (z₁, x)).1 ≠ (f (z₂, x')).1 := by
  classical
  refine ⟨⟨fun q => decide (∃ x, q = f (z₁, x)), fun x => ⟨decide_eq_true ⟨x, rfl⟩, ?_⟩⟩, fun x x' e e' => ne (congrArg Prod.fst (lost (Prod.ext e' e)))⟩
  simp only [decide_eq_false_iff_not]; rintro ⟨x', e⟩
  exact ne (congrArg Prod.fst (lost e)).symm

namespace Stages
variable [Movers] {k : ℕ}

/-! ## 2. Only differences can be seen -/

/-- a unitary table has a trace no bigger than its size, and just as big only if it is `1` -/
theorem trace_le (W : Matrix (Fin n) (Fin n) ℂ) (h : Wᴴ * W = 1) : W.trace.re ≤ n ∧ (W.trace.re = n → W = 1) := by
  have key : ((W - 1)ᴴ * (W - 1)).trace.re = 2 * (n - W.trace.re) := by
    have : (W - 1)ᴴ * (W - 1) = 2 • 1 - W - Wᴴ := by rw [conjTranspose_sub, conjTranspose_one]; simp only [sub_mul, mul_sub, h, one_mul, mul_one, two_smul]; abel
    rw [this, trace_sub, trace_sub, trace_smul, trace_one, trace_conjTranspose, Fintype.card_fin]
    simp; ring
  have sum : ((W - 1)ᴴ * (W - 1)).trace = ((∑ i, ∑ j, normSq ((W - 1) j i) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, ofReal_sum, normSq_eq_conj_mul_self, RCLike.star_def]
  rw [sum, ofReal_re] at key
  have nn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, normSq ((W - 1) j i) := fun i _ => Finset.sum_nonneg fun j _ => normSq_nonneg _
  refine ⟨by have := Finset.sum_nonneg nn; linarith, fun e => ?_⟩
  rw [e, sub_self, mul_zero] at key
  rw [← sub_eq_zero]; ext j i
  have a := (Finset.sum_eq_zero_iff_of_nonneg nn).1 key i (Finset.mem_univ i)
  exact normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => normSq_nonneg _).1 a j (Finset.mem_univ j))

theorem mul_mat (R S : Merged n) : mat R * mat S = (R.flatMap fun v => S.map fun u => mat1 v * mat1 u).sum := by
  induction R with
  | nil => simp [mat]
  | cons v R ih =>
    have : mat (v :: R) = mat1 v + mat R := by simp [mat]
    rw [this, Matrix.add_mul, ih, List.flatMap_cons, List.sum_append]; congr 1
    rw [mat, List.sum_map_mul_left]

/-- **There are more runs than there is of what comes back,** unless the runs are all one -/
theorem more_runs (hn : 0 < n) {R S : Merged n} {c : ℕ} (hc : 1 ≤ c) (h : mat R * mat S = (c : ℂ) • 1) (differ : ∃ u ∈ S, ∃ v ∈ S, mat1 u ≠ mat1 v) : c < R.length * S.length := by
  by_contra q
  have all : ∀ W ∈ (R.flatMap fun v => S.map fun u => mat1 v * mat1 u), W.trace.re ≤ (n : ℝ) ∧ (W.trace.re = (n : ℝ) → W = 1) := fun W hW => by
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hW
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
    exact trace_le _ (by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (mat1 v), mat1_unitary, Matrix.one_mul, mat1_unitary])
  have len : (R.flatMap fun v => S.map fun u => mat1 v * mat1 u).length = R.length * S.length := by simp [List.length_flatMap]
  have tot : ((R.flatMap fun v => S.map fun u => mat1 v * mat1 u).map fun W => W.trace.re).sum = c * n := by
    have : ∀ L : List (Matrix (Fin n) (Fin n) ℂ), (L.map fun W => W.trace.re).sum = L.sum.trace.re := fun L => by induction L with
      | nil => simp
      | cons W L ih => simp [ih, trace_add]
    rw [this, ← mul_mat, h, trace_smul, trace_one, Fintype.card_fin]; simp
  have one : ∀ L : List (Matrix (Fin n) (Fin n) ℂ), (∀ W ∈ L, W.trace.re ≤ n) → (L.map fun W => W.trace.re).sum ≤ L.length * n ∧ (L.length * n ≤ (L.map fun W => W.trace.re).sum → ∀ W ∈ L, W.trace.re = n) := fun L => by
    induction L with
    | nil => intro _; simp
    | cons W L ih =>
      intro hL; obtain ⟨a, b⟩ := ih fun W' h' => hL W' (List.mem_cons_of_mem _ h'); have w := hL W List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨by linarith, fun e W' h' => ?_⟩
      rcases List.mem_cons.1 h' with rfl | h'
      · linarith
      · exact b (by linarith) W' h'
  have le : ((R.flatMap fun v => S.map fun u => mat1 v * mat1 u).length : ℝ) * n ≤ ((R.flatMap fun v => S.map fun u => mat1 v * mat1 u).map fun W => W.trace.re).sum := by
    rw [tot, len]; have : ((R.length * S.length : ℕ) : ℝ) ≤ c := by exact_mod_cast (_root_.not_lt.1 q)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ones := (one _ fun W hW => (all W hW).1).2 le
  obtain ⟨u, hu, v, hv, d⟩ := differ
  cases R with
  | nil =>
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩; simp [mat] at this; exact absurd this.symm (by exact_mod_cast (by omega : c ≠ 0))
  | cons r R =>
    have eq : ∀ u ∈ S, mat1 r * mat1 u = 1 := fun u hu => by
      have m : mat1 r * mat1 u ∈ ((r :: R).flatMap fun v => S.map fun u => mat1 v * mat1 u) := by simp only [List.flatMap_cons, List.mem_append]; exact .inl (List.mem_map_of_mem (f := fun u => mat1 r * mat1 u) hu)
      exact (all _ m).2 (ones _ m)
    apply d
    have a := eq u hu; have b := eq v hv
    have a' := mul_eq_one_comm.1 a
    calc mat1 u = mat1 u * (mat1 r * mat1 v) := by rw [b, Matrix.mul_one]
      _ = mat1 v := by rw [← Matrix.mul_assoc, a', Matrix.one_mul]

end Stages
end Minimal
#print axioms Minimal.no_record_no_choice
#print axioms Minimal.what_chose_leaves_a_trace
#print axioms Minimal.Stages.more_runs
