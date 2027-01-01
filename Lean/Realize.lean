/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalFourteen
import Rings
import JustTogether

/-!
**Every outcome that is recorded comes of a choice that is not.**
Superposition was had from two sentences for choices that leave no record. Here the rest is brought back to those, with one thing done between that leaves a record: finding which strips.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
variable [Movers] {n : ℕ}

/-! ## 1. Any merging of runs is one outcome among some that leave nothing out -/

/-- the run, and then every strip two steps on: minus the run -/
def less (u : Run n) : Run n := u ++ (knock n ++ knock n)

theorem mat1_less (u : Run n) : mat1 (less u) = -mat1 u := by
  rw [less, mat1_append, mat1_append, mat1_knock, smul_mul_smul_comm, I_mul_I, one_mul, neg_smul, one_smul, neg_mul, one_mul]

/-- all the ways to put signs to the runs of `S` -/
def signs : Merged n → Event n
  | [] => [[]]
  | u :: S => (signs S).map (u :: ·) ++ (signs S).map (less u :: ·)

theorem signs_length (S : Merged n) : (signs S).length = 2 ^ S.length := by
  induction S with
  | nil => rfl
  | cons u S ih => simp [signs, ih, pow_succ]; ring

theorem itself (S : Merged n) : S ∈ signs S := by
  induction S with
  | nil => simp [signs]
  | cons u S ih => exact List.mem_append_left _ (List.mem_map_of_mem ih)

/-- how much there is, over all the outcomes -/
def inAll (E : Event n) : Matrix (Fin n) (Fin n) ℂ := (E.map fun S => (mat S)ᴴ * mat S).sum

/-- **Nothing is left out.** With every way to put signs to its `k` runs, the outcomes come to `2 ^ k * k` times all there is -/
theorem nothing_left_out (S : Merged n) : inAll (signs S) = ((2 ^ S.length * S.length : ℕ) : ℂ) • 1 := by
  induction S with
  | nil => simp [signs, inAll, mat]
  | cons u S ih =>
    have pair : ∀ E : Event n, inAll (E.map (u :: ·)) + inAll (E.map (less u :: ·)) = (2 : ℂ) • inAll E + ((2 * E.length : ℕ) : ℂ) • 1 := fun E => by
      induction E with
      | nil => simp [inAll]
      | cons T E ihE =>
        have c : ∀ (v : Run n) (E : Event n), inAll ((T :: E).map (v :: ·)) = (mat1 v + mat T)ᴴ * (mat1 v + mat T) + inAll (E.map (v :: ·)) := fun v E => by simp [inAll, mat]
        have d : inAll (T :: E) = (mat T)ᴴ * mat T + inAll E := by simp [inAll]
        have sq : (mat1 u + mat T)ᴴ * (mat1 u + mat T) + (-mat1 u + mat T)ᴴ * (-mat1 u + mat T) = (2 : ℂ) • ((mat T)ᴴ * mat T) + (2 : ℂ) • 1 := by
          have o := mat1_unitary u
          simp only [conjTranspose_add, conjTranspose_neg, add_mul, mul_add, neg_mul, mul_neg, neg_neg, o, two_smul]; abel
        rw [c, c, d, mat1_less]
        calc _ = ((mat1 u + mat T)ᴴ * (mat1 u + mat T) + (-mat1 u + mat T)ᴴ * (-mat1 u + mat T)) + (inAll (E.map (u :: ·)) + inAll (E.map (less u :: ·))) := by abel
          _ = _ := by rw [sq, ihE, smul_add, List.length_cons, mul_add, mul_one, Nat.cast_add, add_smul]; push_cast; abel
    have : inAll (signs (u :: S)) = inAll ((signs S).map (u :: ·)) + inAll ((signs S).map (less u :: ·)) := by simp [signs, inAll]
    rw [this, pair, ih, signs_length, smul_smul, ← add_smul, List.length_cons]; congr 1; push_cast; ring

/-! ## 2. Every family is runs merged, from one reading -/

theorem from_one_reading (x : Reading n) (P : Fam n) : ∃ S : Merged n, after S [x] = P := by
  have step : ∀ p q : Bool × Bool, ∃ k, Simple.turn^[k] p = q := by
    intro p q
    have : ∀ p q : Bool × Bool, ∃ k : Fin 4, Simple.turn^[k.val] p = q := by decide
    exact ⟨_, (this p q).choose_spec⟩
  induction P with
  | nil => exact ⟨[], rfl⟩
  | cons y P ih =>
    obtain ⟨S, hS⟩ := ih
    choose m hm using fun a => step (x a) (y a)
    obtain ⟨u, hu⟩ := Forcing.any_arrangement (1 : Equiv.Perm (Fin n)) m
    refine ⟨u :: S, ?_⟩
    have : run u x = y := by rw [hu]; funext a; simp [hm]
    show (List.map (run u) [x]) ++ after S [x] = y :: P
    rw [hS]; simp [this]

/-! ## 3. The outcomes of any event, from one merging that can be gone back along and a look at which strips -/

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem adj_map (X : Matrix κ ι GaussianInt) : (Xᴴ).map GaussianInt.toComplex = (X.map GaussianInt.toComplex)ᴴ := by ext a b; simp [conjTranspose_apply, up_star]

/-- `W` made whole: on strips enough for what goes in and all that comes out -/
def wide (N : ℕ) (W : Matrix κ ι GaussianInt) : Matrix (ι ⊕ κ) (ι ⊕ κ) GaussianInt :=
  fromBlocks 0 ((N : GaussianInt) • Wᴴ) ((N : GaussianInt) • W) (((N : GaussianInt) ^ 2) • 1 - W * Wᴴ)

theorem wide_goes_back (N : ℕ) (W : Matrix κ ι GaussianInt) (h : Wᴴ * W = ((N : GaussianInt) ^ 2) • 1) : (wide N W)ᴴ * wide N W = ((N : GaussianInt) ^ 4) • 1 := by
  have sN : star (N : GaussianInt) = N := by simp
  have a : (((N : GaussianInt) ^ 2) • (1 : Matrix κ κ GaussianInt) - W * Wᴴ)ᴴ = ((N : GaussianInt) ^ 2) • 1 - W * Wᴴ := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one, star_pow, sN]
  rw [wide, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, conjTranspose_smul, conjTranspose_smul, conjTranspose_conjTranspose, a, sN, ← fromBlocks_one, fromBlocks_smul]
  have t : W * Wᴴ * (W * Wᴴ) = ((N : GaussianInt) ^ 2) • (W * Wᴴ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  congr 1
  · rw [Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]; congr 1; ring
  · rw [Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.mul_sub, ← Matrix.mul_assoc, h]; simp
  · rw [Matrix.mul_zero, zero_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_assoc, h]; simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sub_self, sub_zero]
    rw [show (N : GaussianInt) * N = (N : GaussianInt) ^ 2 by ring, show (N : GaussianInt) ^ 2 * (N : GaussianInt) ^ 2 = (N : GaussianInt) ^ 4 by ring]; abel
end

/-- **Any event, so.** Let the outcomes of `E` on `n` strips leave nothing out, `N` times over. Take `n (1 + |E| N)` strips. There is one merging of runs there that can be gone back along, its matrix being `2 N ^ 2` times a unitary one. Let what goes in stand on the first `n`, and nothing on the rest. Then what comes out is nothing on the first `n`; and on each of the `N` lots of `n` strips that are set apart for an outcome, it is what that outcome's runs make of what went in, `2 N` times over -/
theorem any_event_from_one_that_goes_back (E : Event n) (N : ℕ) (hE : inAll E = (N : ℂ) • 1) :
    ∃ (m : ℕ) (e : Fin n ⊕ ((Fin E.length × Fin N) × Fin n) ≃ Fin m) (V : Merged m), m = n * (1 + E.length * N) ∧
      (mat V)ᴴ * mat V = ((2 * N ^ 2) ^ 2 : ℂ) • 1 ∧
      ∀ (P : Fam m) (ψ : Fin n → ℂ), (fun s => num P (e s)) = Sum.elim ψ (0 : (Fin E.length × Fin N) × Fin n → ℂ) →
        (fun s => num (after V P) (e s)) = Sum.elim (0 : Fin n → ℂ) (fun p : (Fin E.length × Fin N) × Fin n => 2 * N * (mat (E.get p.1.1) *ᵥ ψ) p.2) := by
  classical
  choose G hG using fun S : Merged n => mat_whole S
  let W : Matrix ((Fin E.length × Fin N) × Fin n) (Fin n) GaussianInt := fun p b => G (E.get p.1.1) p.2 b
  have hW : Wᴴ * W = ((N : GaussianInt) ^ 2) • 1 := by
    have one : (∑ i : Fin E.length, (G (E.get i))ᴴ * G (E.get i)) = (N : GaussianInt) • 1 := by
      apply map_inj
      have : ((∑ i : Fin E.length, (G (E.get i))ᴴ * G (E.get i)).map GaussianInt.toComplex) = ∑ i : Fin E.length, (mat (E.get i))ᴴ * mat (E.get i) := by
        ext a b; simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun (congrFun (show ((G (E.get i))ᴴ * G (E.get i)).map GaussianInt.toComplex = (mat (E.get i))ᴴ * mat (E.get i) by rw [Matrix.map_mul, adj_map, hG]) a) b
        simpa using this
      rw [this]
      have l : inAll E = ∑ i : Fin E.length, (mat (E.get i))ᴴ * mat (E.get i) := by
        rw [inAll, ← List.sum_ofFn]; congr 1
        conv_lhs => rw [← List.ofFn_get E, List.map_ofFn]
        rfl
      rw [← l, hE]; ext a b; by_cases ab : a = b <;> simp [ab, Matrix.one_apply]
    refine Matrix.ext fun a b => ?_
    have := congrFun (congrFun one a) b
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] at this
    change ∑ p : (Fin E.length × Fin N) × Fin n, star (G (E.get p.1.1) p.2 a) * G (E.get p.1.1) p.2 b = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
    rw [this]; simp [Matrix.smul_apply, pow_two, mul_assoc]
  let e := Fintype.equivFin (Fin n ⊕ ((Fin E.length × Fin N) × Fin n))
  obtain ⟨V, hV⟩ := every_doubled (Matrix.reindex e e (wide N W))
  have hm : mat V = (2 : ℂ) • Matrix.reindex e e ((wide N W).map GaussianInt.toComplex) := by rw [hV]; rfl
  refine ⟨_, e, V, ?_, ?_, fun P ψ hP => ?_⟩
  · simp [Fintype.card_sum, Fintype.card_prod]; ring
  · have w := congrArg (fun M : Matrix _ _ GaussianInt => M.map GaussianInt.toComplex) (wide_goes_back N W hW)
    rw [Matrix.map_mul, adj_map] at w
    rw [hm, conjTranspose_smul, smul_mul_smul_comm, Matrix.conjTranspose_reindex, ← Matrix.reindexLinearEquiv_apply ℂ ℂ, ← Matrix.reindexLinearEquiv_apply ℂ ℂ, Matrix.reindexLinearEquiv_mul, w]
    ext a b; by_cases ab : a = b <;> simp [ab, Matrix.one_apply] <;> ring
  · have q : num P = (Sum.elim ψ (0 : (Fin E.length × Fin N) × Fin n → ℂ)) ∘ e.symm := by funext s; have := congrFun hP (e.symm s); simpa using this
    funext s
    rw [num_after, hm, q, Matrix.smul_mulVec, Pi.smul_apply]
    have r : (Matrix.reindex e e ((wide N W).map GaussianInt.toComplex) *ᵥ (Sum.elim ψ (0 : (Fin E.length × Fin N) × Fin n → ℂ) ∘ e.symm)) (e s) = ((wide N W).map GaussianInt.toComplex *ᵥ Sum.elim ψ (0 : (Fin E.length × Fin N) × Fin n → ℂ)) s := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_assoc]
    rw [r]
    cases s with
    | inl a => simp [wide, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr p =>
      have g : ∀ b, GaussianInt.toComplex (((N : GaussianInt) • W) p b) = N * mat (E.get p.1.1) p.2 b := fun b => by
        rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
        exact congrArg _ (congrFun (congrFun (hG (E.get p.1.1)) p.2) b)
      simp only [wide, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

end Minimal.Stages
#print axioms Minimal.Stages.nothing_left_out
#print axioms Minimal.Stages.from_one_reading
#print axioms Minimal.Stages.wide_goes_back
#print axioms Minimal.Stages.any_event_from_one_that_goes_back
