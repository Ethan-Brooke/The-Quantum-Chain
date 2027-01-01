/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Takes

/-!
**Two systems that have no reference in common.**
Each strip is told against the reference of its own system. One reference may be any number of steps ahead of the other. What the two systems are together is then fixed up to a factor `i ^ g`, and no weight depends on `g`.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
open Simple (turn val)
variable {m n : ℕ}

/-- the steps that bring a strip from the marked place to `p` -/
def upTo (p : Place) : ℕ := if p = (true, true) then 0 else if p = turn (true, true) then 1 else if p = turn^[2] (true, true) then 2 else 3
theorem upTo_is : ∀ p : Place, turn^[upTo p] (true, true) = p := by decide

/-- the strip of a pair: it makes the steps of both, and the second is told against a reference that is `g` steps ahead -/
def both (g : ℕ) (x : Reading m) (y : Reading n) : Fin m × Fin n → Place := fun p => turn^[g + upTo (y p.2)] (x p.1)

theorem val_steps (k : ℕ) (p : Place) : Simple.val (turn^[k] p) = I ^ k * Simple.val p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Simple.val_turn, ih, pow_succ']; ring

theorem val_first : Simple.val (true, true) = 1 + I := by simp [Simple.val]
theorem one_I : (1 + I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this

/-- a pair of configurations: the product, up to the factor `i ^ g / (1 + i)` -/
theorem both_val (g : ℕ) (x : Reading m) (y : Reading n) (i : Fin m) (j : Fin n) : Simple.val (both g x y (i, j)) = I ^ g / (1 + I) * (vec x i * vec y j) := by
  have h : vec y j = I ^ upTo (y j) * (1 + I) := by
    rw [← val_first, ← val_steps, upTo_is]; rfl
  rw [h, both, val_steps, pow_add]
  have o := one_I
  change I ^ g * I ^ upTo (y j) * vec x i = _
  field_simp

/-- **Two systems prepared apart.** Over all pairs of a copy of the one and a copy of the other the numbers add up to the product, whatever the relation `g` of the references -/
theorem apart (g : ℕ) (P : Fam m) (Q : Fam n) (p : Fin m × Fin n) :
    ((P.map fun x => (Q.map fun y => Simple.val (both g x y p)).sum).sum) = I ^ g / (1 + I) * (num P p.1 * num Q p.2) := by
  obtain ⟨i, j⟩ := p
  have nQ : num Q j = (Q.map fun y => vec y j).sum := by simp only [num]; induction Q with
    | nil => rfl
    | cons y Q ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  have nP : num P i = (P.map fun x => vec x i).sum := by simp only [num]; induction P with
    | nil => rfl
    | cons y Q ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  simp only [both_val, List.sum_map_mul_left]
  rw [← nQ, nP]
  simp only [mul_comm (vec _ i) _, List.sum_map_mul_left]; ring

/-- the numbers of the two together -/
noncomputable def pairNum (g : ℕ) (P : Fam m) (Q : Fam n) : Fin m × Fin n → ℂ := fun p => (P.map fun x => (Q.map fun y => Simple.val (both g x y p)).sum).sum

theorem size_I (g : ℕ) (z : ℂ) : normSq (I ^ g / (1 + I) * z) = normSq z / 2 := by
  rw [normSq_mul, normSq_div, map_pow, normSq_I, one_pow, normSq_apply (1 + I)]; norm_num; ring

/-- **No question tells the relation of the references.** Any table, also one that joins the two systems, gives the same sizes for every `g` -/
theorem no_telling {α : Type*} (g g' : ℕ) (P : Fam m) (Q : Fam n) (M : Matrix α (Fin m × Fin n) ℂ) (a : α) :
    normSq ((M *ᵥ pairNum g P Q) a) = normSq ((M *ᵥ pairNum g' P Q) a) := by
  have h : ∀ g, pairNum g P Q = (I ^ g / (1 + I)) • fun p : Fin m × Fin n => num P p.1 * num Q p.2 := fun g => by funext p; exact apart g P Q p
  rw [h g, h g', mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, size_I, size_I]

/-- **Questions put to each apart have the product of the sizes** -/
theorem each_apart {α β : Type*} (g : ℕ) (P : Fam m) (Q : Fam n) (A : Matrix α (Fin m) ℂ) (B : Matrix β (Fin n) ℂ) (a : α) (b : β) :
    2 * normSq (((of fun (p : α × β) (q : Fin m × Fin n) => A p.1 q.1 * B p.2 q.2) *ᵥ pairNum g P Q) (a, b)) = normSq ((A *ᵥ num P) a) * normSq ((B *ᵥ num Q) b) := by
  have h : pairNum g P Q = (I ^ g / (1 + I)) • fun p : Fin m × Fin n => num P p.1 * num Q p.2 := by funext p; exact apart g P Q p
  have k : ((of fun (p : α × β) (q : Fin m × Fin n) => A p.1 q.1 * B p.2 q.2) *ᵥ fun p : Fin m × Fin n => num P p.1 * num Q p.2) (a, b) = (A *ᵥ num P) a * (B *ᵥ num Q) b := by
    simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul, size_I, k, normSq_mul]; ring

end Minimal.Stages
#print axioms Minimal.Stages.apart
#print axioms Minimal.Stages.no_telling
#print axioms Minimal.Stages.each_apart
