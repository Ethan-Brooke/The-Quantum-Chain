/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Context

/-!
**Superposition from two sentences.**
The question: if nothing anywhere recorded which way it went, can it always be brought back to how it was?

There are some ways, and no record of which. **An account** of that says: each time, some of the ways are there, and which ones goes by chance. Those that are there are compared in common, so that they add. One way at a time is an account. So is all of them together, and so is anything between.
1. No way is singled out: the chance of a set of ways goes by how many there are in it, and not by which.
2. It can be brought back: something brings every start home, up to a common factor, whichever ways were there.
Then all the ways are there, every time; or else the ways are all the same one, up to a factor.
-/
set_option autoImplicit false
open Matrix Complex

namespace Undo

/-- **For a plain toss it is enough that a process which keeps no record erases nothing held.** One way each time, and no two starts that differ ever come to be the same. Then all the ways that ever happen do the same -/
theorem nothing_held_erased_no_choice {A K : Type} [Fintype A] (way : K → A → A) (p : K → ℝ)
    (held : ∀ k l i i', 0 < p k → 0 < p l → way k i = way l i' → i = i') : ∀ k l, 0 < p k → 0 < p l → way k = way l := by
  intro k l hk hl
  have inj : Function.Injective (way k) := fun i i' e => held k k i i' hk hk e
  funext i
  obtain ⟨i', e⟩ := (Finite.injective_iff_surjective.1 inj) (way l i)
  rw [held k l i' i hk hl e] at e; exact e

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- a strip put through its four states, and what must then be nought -/
theorem four_states (P Q B α β : ℂ) (h : ∀ s : Bool × Bool, (P + α * Simple.val s) * Simple.val s = B * (Q + β * Simple.val s)) : α = 0 ∧ P = β * B := by
  have v1 : Simple.val (true, true) = 1 + I := by simp [Simple.val]
  have v2 : Simple.val (false, false) = -1 - I := by simp [Simple.val]; ring
  have v3 : Simple.val (false, true) = -1 + I := by simp [Simple.val]
  have v4 : Simple.val (true, false) = 1 - I := by simp [Simple.val]; ring
  have e1 := h (true, true); have e2 := h (false, false); have e3 := h (false, true); have e4 := h (true, false)
  rw [v1] at e1; rw [v2] at e2; rw [v3] at e3; rw [v4] at e4
  have z : α * I = 0 := by linear_combination (e1 + e2 - e3 - e4) / 8
  have y : (P - β * B) * (1 + I) = 0 := by linear_combination (e1 - e2) / 2
  refine ⟨(mul_eq_zero.1 z).resolve_right I_ne_zero, sub_eq_zero.1 ((mul_eq_zero.1 y).resolve_right fun e => ?_)⟩
  have := congrArg Complex.re e; simp at this

/-- **What brings every start home does nothing but a common factor.** The starts are the readings of the strips, and nothing else is asked -/
theorem home_from_every_start (A : Matrix ι ι ℂ) (h : ∀ x : ι → Bool × Bool, ∃ c : ℂ, A *ᵥ (fun a => Simple.val (x a)) = c • fun a => Simple.val (x a)) : ∃ c : ℂ, A = c • 1 := by
  have nz : ∀ s, Simple.val s ≠ 0 := fun s e => by
    have := congrArg Complex.re e
    rcases s with ⟨_ | _, _ | _⟩ <;> simp [Simple.val] at this
  -- four values at one strip, the others as they are
  have key : ∀ a b, a ≠ b → A b a = 0 ∧ A a a = A b b ∨ A b a = 0 ∧ ∀ x : ι → Bool × Bool, ∑ d ∈ Finset.univ.erase a, A b d * Simple.val (x d) = A a a * Simple.val (x b) := fun a b ab => by
    right
    have eq : ∀ (x : ι → Bool × Bool) s, (∑ d ∈ Finset.univ.erase a, A b d * Simple.val (x d) + A b a * Simple.val s) * Simple.val s = Simple.val (x b) * (∑ d ∈ Finset.univ.erase a, A a d * Simple.val (x d) + A a a * Simple.val s) := fun x s => by
      obtain ⟨c, hc⟩ := h (Function.update x a s)
      have row : ∀ r, ∑ d ∈ Finset.univ.erase a, A r d * Simple.val (x d) + A r a * Simple.val s = c * Simple.val (Function.update x a s r) := fun r => by
        have := congrFun hc r
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
        rw [← this, ← Finset.sum_erase_add _ _ (Finset.mem_univ a), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
      rw [row b, row a, Function.update_self, Function.update_of_ne ab.symm]; ring
    have solve := fun x : ι → Bool × Bool => four_states _ _ _ _ _ (eq x)
    exact ⟨(solve fun _ => (true, true)).1, fun x => (solve x).2⟩
  have off : ∀ a b, a ≠ b → A b a = 0 := fun a b ab => (key a b ab).elim And.left And.left
  have diag : ∀ a b, a ≠ b → A a a = A b b := fun a b ab => by
    rcases key a b ab with k | k
    · exact k.2
    · have := k.2 fun _ => (true, true)
      rw [Finset.sum_eq_single b (fun d _ hd => by rw [off d b hd, zero_mul]) (fun hb => absurd (Finset.mem_erase.2 ⟨ab.symm, Finset.mem_univ b⟩) hb)] at this
      exact (mul_right_cancel₀ (nz _) this).symm
  rcases isEmpty_or_nonempty ι with e | ⟨⟨o⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨A o o, ?_⟩
    ext b a
    by_cases ab : a = b
    · subst ab; by_cases oa : o = a
      · subst oa; simp
      · simp [diag o a oa]
    · simp [off a b ab, Matrix.one_apply_ne (Ne.symm ab)]

variable {K J : Type} [Fintype K] [DecidableEq K]

/-- the ways of a set, there together -/
def there (U : K → Matrix ι ι ℂ) (C : Finset K) : Matrix ι ι ℂ := ∑ k ∈ C, U k

/-- **It can be brought back.** Something, of any number of parts, brings every start home up to a common factor, whichever ways were there; and something does come home -/
def BroughtBack (U : K → Matrix ι ι ℂ) (p : Finset K → ℝ) (N : J → Matrix ι ι ℂ) : Prop :=
  ∀ C, 0 < p C → (∀ j, ∀ x : ι → Bool × Bool, ∃ c : ℂ, (N j * there U C) *ᵥ (fun a => Simple.val (x a)) = c • fun a => Simple.val (x a)) ∧ ∃ j, N j * there U C ≠ 0

/-- **No way is singled out** -/
def NoneSingled (p : Finset K → ℝ) : Prop := ∀ C D : Finset K, C.card = D.card → p C = p D

/-- **Brought back, there is always the one sum.** Any two sets of ways that are ever there come to the same, up to a factor -/
theorem always_one_sum {U : K → Matrix ι ι ℂ} {p : Finset K → ℝ} {N : J → Matrix ι ι ℂ} (b : BroughtBack U p N) {C D : Finset K} (hC : 0 < p C) (hD : 0 < p D) : ∃ c : ℂ, there U D = c • there U C := by
  obtain ⟨hc, j, nz⟩ := b C hC
  obtain ⟨c, ec⟩ := home_from_every_start _ (hc j); obtain ⟨d, ed⟩ := home_from_every_start _ ((b D hD).1 j)
  have c0 : c ≠ 0 := fun z => nz (by rw [ec, z, zero_smul])
  have inv : (c⁻¹ • there U C) * N j = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_smul, ec, smul_smul, inv_mul_cancel₀ c0, one_smul])
  refine ⟨d * c⁻¹, ?_⟩
  calc there U D = (c⁻¹ • there U C) * N j * there U D := by rw [inv, one_mul]
    _ = (c⁻¹ • there U C) * (d • 1) := by rw [Matrix.mul_assoc, ed]
    _ = _ := by rw [Matrix.mul_smul, mul_one, smul_smul]

/-- **If ever some of the ways are there and not all, the ways are all one way up to a factor** -/
theorem all_or_no_choice {U : K → Matrix ι ι ℂ} {p : Finset K → ℝ} {N : J → Matrix ι ι ℂ} (s : NoneSingled p) (b : BroughtBack U p N)
    (unitU : ∀ k, IsUnit (U k)) {C : Finset K} (hC : 0 < p C) (part : C ≠ Finset.univ) : ∀ k l, ∃ c : ℂ, U k = c • U l := by
  obtain ⟨hc, j, nz⟩ := b C hC
  obtain ⟨c, ec⟩ := home_from_every_start _ (hc j)
  have c0 : c ≠ 0 := fun z => nz (by rw [ec, z, zero_smul])
  have unit : (c⁻¹ • there U C) * N j = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_smul, ec, smul_smul, inv_mul_cancel₀ c0, one_smul])
  have ne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact nz (by simp [there])
  have lt : C.card < Fintype.card K := (Finset.card_lt_univ_of_notMem (x := (by classical exact (Finset.exists_of_ssubset (Finset.ssubset_univ_iff.2 part)).choose)) (Finset.exists_of_ssubset (Finset.ssubset_univ_iff.2 part)).choose_spec.2)
  have sums : ∀ D : Finset K, D.card = C.card → ∃ d : ℂ, ∑ k ∈ D, N j * U k = d • 1 := fun D hD => by
    obtain ⟨d, ed⟩ := home_from_every_start _ ((b D (by rw [s D C hD]; exact hC)).1 j)
    exact ⟨d, by rw [← ed, there, Matrix.mul_sum]⟩
  -- one way put in the place of another changes the sum by a plain factor
  have swap : ∀ k l, ∃ d : ℂ, N j * U k - N j * U l = d • 1 := fun k l => by
    by_cases kl : k = l
    · exact ⟨0, by rw [kl]; simp⟩
    obtain ⟨D, hkD, hDl, hD⟩ := Finset.exists_subsuperset_card_eq (s := {k}) (t := Finset.univ.erase l) (n := C.card)
      (by simpa using kl) (by simpa using ne.card_pos) (by rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]; omega)
    have kD : k ∈ D := hkD (Finset.mem_singleton_self k)
    have lD : l ∉ D := fun h => (Finset.mem_erase.1 (hDl h)).1 rfl
    have lE : l ∉ D.erase k := fun h => lD (Finset.mem_of_mem_erase h)
    obtain ⟨d, ed⟩ := sums D hD
    obtain ⟨d', ed'⟩ := sums (insert l (D.erase k)) (by rw [Finset.card_insert_of_notMem lE, Finset.card_erase_of_mem kD, hD]; have := ne.card_pos; omega)
    rw [Finset.sum_insert lE] at ed'; rw [← Finset.add_sum_erase D _ kD] at ed
    exact ⟨d - d', by rw [sub_smul, ← ed, ← ed']; abel⟩
  have each : ∀ k, ∃ d : ℂ, N j * U k = d • 1 := fun k => by
    choose f hf using fun l => swap l k
    have : ∑ l ∈ C, N j * U l = (C.card : ℂ) • (N j * U k) + (∑ l ∈ C, f l) • 1 := by
      have : ∀ l ∈ C, N j * U l = N j * U k + f l • 1 := fun l _ => by rw [← hf l]; abel
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_smul, Nat.cast_smul_eq_nsmul]
    obtain ⟨d, ed⟩ := sums C rfl
    have m0 : (C.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ne.card_pos.ne'
    refine ⟨(C.card : ℂ)⁻¹ * (d - ∑ l ∈ C, f l), ?_⟩
    rw [mul_smul, sub_smul, ← ed, this, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ m0, one_smul]
  intro k l
  obtain ⟨d, ed⟩ := each k; obtain ⟨e, ee⟩ := each l
  have back : ∀ (k : K) (d : ℂ), N j * U k = d • 1 → U k = d • (c⁻¹ • there U C) := fun k d h => by
    calc U k = (c⁻¹ • there U C) * N j * U k := by rw [unit, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_smul, mul_one]
  by_cases e0 : e = 0
  · have z : U l = 0 := by rw [back l e ee, e0, zero_smul]
    obtain ⟨w, hw⟩ := unitU l
    have o : (1 : Matrix ι ι ℂ) = 0 := by rw [← w.mul_inv, hw, z, zero_mul]
    exact ⟨0, by rw [← mul_one (U k), o, mul_zero, zero_smul]⟩
  · exact ⟨d * e⁻¹, by rw [back k d ed, back l e ee, smul_smul (d * e⁻¹) e, mul_assoc, inv_mul_cancel₀ e0, mul_one]⟩

/-- **Superposition from the two sentences.** Any number of strips and any number of ways, each of which can be gone back along. At least two of them truly differ. Of all the accounts there are, one way at a time, all together or anything between: if no way is singled out, and it can be brought back, then all the ways are there together, every time -/
theorem just_together {U : K → Matrix ι ι ℂ} {p : Finset K → ℝ} {N : J → Matrix ι ι ℂ} (pos : ∀ C, 0 ≤ p C) (one : ∑ C, p C = 1) (s : NoneSingled p) (b : BroughtBack U p N)
    (unitU : ∀ k, IsUnit (U k)) (choice : ∃ k l, ∀ c : ℂ, U k ≠ c • U l) : p Finset.univ = 1 ∧ ∀ C, C ≠ Finset.univ → p C = 0 := by
  have z : ∀ C, C ≠ Finset.univ → p C = 0 := fun C hC => by
    by_contra n
    obtain ⟨k, l, h⟩ := choice
    obtain ⟨c, e⟩ := all_or_no_choice s b unitU (lt_of_le_of_ne (pos C) (Ne.symm n)) hC k l
    exact h c e
  exact ⟨by rw [← one]; exact (Finset.sum_eq_single _ (fun C _ h => z C h) (by simp)).symm, z⟩
end

/-- the occupant's two ways: left alone, or exchanged with a step -/
noncomputable def ways : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b => if b then I • X else 1

/-- **There is such an account.** On the occupant: all together, every time, meets both sentences, and the two ways truly differ -/
theorem the_occupant_has_one : let p : Finset Bool → ℝ := fun C => if C = Finset.univ then 1 else 0
    (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧ NoneSingled p ∧ BroughtBack ways p (fun _ : Unit => 1 + I ^ 3 • X) ∧ (∀ k, IsUnit (ways k)) ∧ ∃ k l, ∀ c : ℂ, ways k ≠ c • ways l := by
  have XX : X * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have I3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have two : (1 + I ^ 3 • X) * there ways Finset.univ = (2 : ℂ) • 1 := by
    have : there ways Finset.univ = I • X + 1 := by simp [there, ways]
    rw [this, I3]
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, XX, smul_smul, mul_neg, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, two_smul]; abel
  intro p
  refine ⟨fun C => by simp only [p]; split_ifs <;> norm_num, by simp only [p]; rw [Finset.sum_ite_eq']; exact if_pos (Finset.mem_univ _), fun C D h => ?_, fun C hC => ?_, fun k => ?_, true, false, fun c e => ?_⟩
  · have : C = Finset.univ ↔ D = Finset.univ := by rw [← Finset.card_eq_iff_eq_univ, ← Finset.card_eq_iff_eq_univ, h]
    simp only [p, this]
  · have hC : C = Finset.univ := by by_contra n; simp only [p, if_neg n] at hC; exact lt_irrefl _ hC
    subst hC
    refine ⟨fun _ x => ⟨2, by rw [two, Matrix.smul_mulVec, Matrix.one_mulVec]⟩, (), fun e => ?_⟩
    rw [two] at e; have := congrFun (congrFun e 0) 0; simp at this
  · cases k
    · simp [ways]
    · refine IsUnit.of_mul_eq_one (-I • X) ?_
      simp only [ways, if_true, Matrix.smul_mul, Matrix.mul_smul, XX, smul_smul, mul_neg, neg_mul, I_mul_I, neg_neg, one_smul]
  · have := congrFun (congrFun e 0) 1; simp [ways, X] at this

/-- strip 2 stepped three times -/
noncomputable def later : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -I]

/-- **The interferometer's two outcomes come of such a choice, a record of the strip, and such a choice again.** Left alone plus exchanged, with no step, can't be brought back, and here is where its record is -/
theorem the_outcomes_have_a_record_between : let V := later * (1 + I • X) * later
    V * !![1, 0; 0, 0] * V = 1 + X ∧ V * !![0, 0; 0, 1] * V = 1 - X := by
  have v : later * (1 + I • X) * later = !![1, 1; 1, -1] := by
    have : (1 + I • X : Matrix (Fin 2) (Fin 2) ℂ) = !![1, I; I, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    rw [this]; ext i j; fin_cases i <;> fin_cases j <;> simp [later, Matrix.mul_apply, Fin.sum_univ_two]
  intro V; simp only [V, v]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]

end Undo
#print axioms Undo.nothing_held_erased_no_choice
#print axioms Undo.home_from_every_start
#print axioms Undo.always_one_sum
#print axioms Undo.all_or_no_choice
#print axioms Undo.just_together
#print axioms Undo.the_occupant_has_one
#print axioms Undo.the_outcomes_have_a_record_between
