/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperOwn

/-!
**The article's statements on what a record fixes, on superposition, and on what can be asked of a raw system.**
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val Step)

/-- **What a record fixes.** (a) A step changes the first output exactly where the two show the same, and the second exactly where they don't. (b) Let `f` be a way of moving that can be taken back. Say that a yes or no about the strip is left alone by it exactly when the records settle it. With a record there is just one such way: to turn over the output that has no record, and to stay with both recorded. With none it goes through all four places. (c) What is left with the first output recorded, and with both -/
theorem what_a_record_fixes :
    (∀ p : Spot, ((turn p).1 ≠ p.1 ↔ p.1 = p.2) ∧ ((turn p).2 ≠ p.2 ↔ p.1 ≠ p.2)) ∧
    (∀ (r : Bool × Bool), r ≠ (false, false) → ∀ f : Equiv.Perm Spot, (∀ d : Spot → Bool, (∀ x, d (f x) = d x) ↔ ∀ x y, seenBy r x = seenBy r y → d x = d y) ↔ ∀ x, f x = ownStep r x) ∧
    (∀ f : Equiv.Perm Spot, (∀ d : Spot → Bool, (∀ x, d (f x) = d x) ↔ ∀ x y, d x = d y) → ∀ x y, ∃ k : ℕ, (f ^ k) x = y) ∧
    (∀ d : Spot → Bool, (∀ x, d (turn x) = d x) ↔ ∀ x y, d x = d y) ∧
    (Finset.univ.filter fun p : Spot => p.1 = true) = {(true, false), (true, true)} ∧ ownStep (true, false) (true, false) = (true, true) ∧ ownStep (true, false) (true, true) = (true, false) ∧
    (Finset.univ.filter fun p : Spot => p.1 = true ∧ p.2 = true) = {(true, true)} := by
  have both : ∀ (r : Bool × Bool) (f : Spot → Spot), (∀ d : Spot → Bool, (∀ x, d (f x) = d x) ↔ ∀ x y, seenBy r x = seenBy r y → d x = d y) ↔ KeepsRecords r f ∧ HoldsNothingElse r f := fun r f => by
    constructor
    · intro h
      refine ⟨fun x => ?_, fun d q => (h d).1 q⟩
      have := (h fun y => decide (seenBy r y = seenBy r x)).2 (fun a b e => by simp only [e]) x
      simpa using this
    · rintro ⟨a, b⟩ d
      exact ⟨fun q => b d q, fun q x => q _ _ (a x)⟩
  have none_ : ∀ x y : Spot, seenBy (false, false) x = seenBy (false, false) y := fun _ _ => rfl
  refine ⟨by decide, fun r hr f => ?_, fun f h => ?_, by decide, by decide, by decide, by decide, by decide⟩
  · rw [both]
    refine ⟨fun h => no_other_rule r hr f h.1 h.2, fun h => ?_⟩
    have e : (f : Spot → Spot) = ownStep r := funext h
    rw [e]; exact own_step_does r
  · exact raw_goes_through_all f fun d q x y _ => (h d).1 q x y

variable [Movers] {n : ℕ}

/-- **Superposition.** Where each two strips can be exchanged: every table has a closed run, and every list of configurations; one strip alone comes to nothing; and an operation that moves nothing counts for nothing -/
theorem superposition :
    (2 ≤ n → (∀ a b : Fin n, a ≠ b → ∃ c, Movers.mv n c = Equiv.swap a b) →
      (∀ G : Matrix (Fin n) (Fin n) GaussianInt, ∃ w : Run n, mat1 w = 1 ∧ ∀ x : Reading n, own w (vec x) = (2 + 2 * I : ℂ) • (cx G *ᵥ vec x)) ∧
      ∀ (P : Fam n) (x : Reading n), ∃ w : Run n, (∀ y, run w y = y) ∧ own w (vec x) = (2 + 2 * I : ℂ) • num P) ∧
    (∀ (w : Run 1), mat1 w = 1 → ∀ x : Reading 1, own w (vec x) = 0) ∧
    ∀ (u w : Run n) (c : Fin (Movers.many n)), Movers.mv n c = 1 → ∀ x : Reading n, own (u ++ .inr c :: w) (vec x) = own (u ++ w) (vec x) :=
  ⟨fun hn ex => ⟨fun G => (one_occupant_own hn ex G).imp fun w h => ⟨h.1, fun x => h.2 _⟩, every_list hn ex⟩, fun w h x => alone_nothing w h _, fun u w c h x => waiting_is_nothing u w c h _⟩

/-! ## Without the pairs -/

/-- a power of `-i`, by how many steps -/
noncomputable def back (k : ZMod 4) : ℂ := (-I) ^ k.val
omit [Movers] in
theorem back_one : ∀ k : ZMod 4, back (k + 1) = -I * back k := by
  have h := I_sq
  intro k; fin_cases k
  · show (-I : ℂ) ^ 1 = -I * (-I) ^ 0; ring
  · show (-I : ℂ) ^ 2 = -I * (-I) ^ 1; ring
  · show (-I : ℂ) ^ 3 = -I * (-I) ^ 2; ring
  · show (-I : ℂ) ^ 0 = -I * (-I) ^ 3
    linear_combination (1 - I ^ 2) * h
omit [Movers] in
theorem back_less (k : ZMod 4) (j : ℕ) : back (k - j) = I ^ j * back k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := back_one (k - (j + 1 : ℕ)); rw [show k - ((j + 1 : ℕ) : ZMod 4) + 1 = k - j by push_cast; ring, ih] at a
    rw [pow_succ]; linear_combination (-I) * a + back (k - (j + 1 : ℕ)) * I_sq

/-- how three strips stand against an answer that names a place for each -/
noncomputable def against (o : Fin 3 → ZMod 4) (F : List (Place 3)) : ℂ := (fun a => back (o a)) ⬝ᵥ comes F

omit [Movers] in
theorem against_step (o : Fin 3 → ZMod 4) (s : Fin 3) (F : List (Place 3)) : against (Function.update o s (o s + 1)) (oneOn s F) = against o F := by
  unfold against dotProduct
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [comes_oneOn]; beta_reduce
  by_cases h : a = s
  · subst h; rw [Function.update_self, if_pos rfl, back_one]; linear_combination (-back (o a) * comes F a) * I_sq
  · rw [Function.update_of_ne h, if_neg h]
omit [Movers] in
theorem against_swap (o : Fin 3 → ZMod 4) (s t : Fin 3) (F : List (Place 3)) : against (o ∘ Equiv.swap s t) (swapped s t F) = against o F := by
  unfold against dotProduct
  rw [← Equiv.sum_comp (Equiv.swap s t)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [comes_swapped]; simp

/-- three strips, one moment each, that stand as `d` says -/
def standing (d : Fin 3 → ZMod 4) : List (Place 3) := [(0, turn^[(d 0).val] (true, true)), (1, turn^[(d 1).val] (true, true)), (2, turn^[(d 2).val] (true, true))]

/-- in whole numbers -/
def whole2 (k : ZMod 4) : ℤ × ℤ := if k = 0 then (1, 1) else if k = 1 then (1, -1) else if k = 2 then (-1, -1) else (-1, 1)
omit [Movers] in
theorem back_val : ∀ k : ZMod 4, back k * (1 + I) = ((whole2 k).1 : ℂ) + ((whole2 k).2 : ℂ) * I := by
  have h := I_sq
  intro k; fin_cases k
  · show (-I : ℂ) ^ 0 * (1 + I) = ((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * I; push_cast; ring
  · show (-I : ℂ) ^ 1 * (1 + I) = ((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * I; push_cast; linear_combination (-1 : ℂ) * h
  · show (-I : ℂ) ^ 2 * (1 + I) = ((-1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * I; push_cast; linear_combination (1 + I) * h
  · show (-I : ℂ) ^ 3 * (1 + I) = ((-1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * I; push_cast; linear_combination (-I ^ 2 - I + 1) * h
omit [Movers] in
theorem against_standing (o d : Fin 3 → ZMod 4) : normSq (against o (standing d)) = (((∑ a, (whole2 (o a - d a)).1) ^ 2 + (∑ a, (whole2 (o a - d a)).2) ^ 2 : ℤ) : ℝ) := by
  have one : ∀ k e : ZMod 4, back k * val (turn^[e.val] (true, true)) = ((whole2 (k - e)).1 : ℂ) + ((whole2 (k - e)).2 : ℂ) * I := fun k e => by
    have := back_less k e.val; rw [ZMod.natCast_zmod_val] at this
    rw [← back_val, this, val_steps, val_first]; ring
  have c : against o (standing d) = ((∑ a, (whole2 (o a - d a)).1 : ℤ) : ℂ) + ((∑ a, (whole2 (o a - d a)).2 : ℤ) : ℂ) * I := by
    simp only [against, dotProduct, standing, comes_cons, comes_nil, Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply, Pi.single_apply]
    simp [one]; ring
  rw [c, normSq_apply]; simp; ring

omit [Movers] in
theorem right_ones (d : Fin 3 → ZMod 4) (f : ℤ → ℤ) : ∑ j : ZMod 4, f ((∑ a, (whole2 ((d a + j) - d a)).1) ^ 2 + (∑ a, (whole2 ((d a + j) - d a)).2) ^ 2) = 4 * f 18 := by
  simp only [add_sub_cancel_left]
  have : ∀ j : ZMod 4, (∑ _a : Fin 3, (whole2 j).1) ^ 2 + (∑ _a : Fin 3, (whole2 j).2) ^ 2 = 18 := by decide
  simp only [this]; simp
omit [Movers] in
theorem all_ones (d : Fin 3 → ZMod 4) (f : ℤ → ℤ) : ∑ o : Fin 3 → ZMod 4, f ((∑ a, (whole2 (o a - d a)).1) ^ 2 + (∑ a, (whole2 (o a - d a)).2) ^ 2) = ∑ o : Fin 3 → ZMod 4, f ((∑ a, (whole2 (o a)).1) ^ 2 + (∑ a, (whole2 (o a)).2) ^ 2) :=
  Fintype.sum_equiv (Equiv.subRight d) _ _ fun o => rfl

omit [Movers] in
/-- **The pairs can't be left out.** Here is a way of asking after three strips that keeps every condition but that one. It names their sixteen ways of standing rightly in 27 cases of 80 -/
theorem without_the_pairs : ∃ ν : (Fin 3 → ZMod 4) → List (Place 3) → ℝ, (∀ o F G, F.Perm G → ν o F = ν o G) ∧ (∀ o F s x, ν o (F ++ [(s, x), (s, turn (turn x))]) = ν o F) ∧ (∀ o F, ν o (allOn F) = ν o F) ∧
    (∀ o, ν o [] = 0) ∧ (∀ o F, 0 ≤ ν o F) ∧ (∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) ∧ (∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) ∧
    ∀ d, (∑ j : ZMod 4, ν (fun a => d a + j) (standing d)) / ∑ o, ν o (standing d) = 27 / 80 := by
  refine ⟨fun o F => normSq (against o F) ^ 2, fun o F G h => ?_, fun o F s x => ?_, fun o F => ?_, fun o => ?_, fun o F => sq_nonneg _, fun s F => ?_, fun s t F => ?_, fun d => ?_⟩
  · simp only [against, comes_perm h]
  · simp only [against, comes_cancels]
  · simp only [against, Count.comes_turned, dotProduct_smul, smul_eq_mul, normSq_mul, normSq_I, one_mul]
  · simp [against, comes_nil]
  · let e : (Fin 3 → ZMod 4) ≃ (Fin 3 → ZMod 4) := ⟨fun o => Function.update o s (o s + 1), fun o => Function.update o s (o s - 1), fun o => by simp, fun o => by simp⟩
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun o _ => by show normSq (against (Function.update o s (o s + 1)) _) ^ 2 = _; rw [against_step]
  · let e : (Fin 3 → ZMod 4) ≃ (Fin 3 → ZMod 4) := (Equiv.swap s t).arrowCongr (Equiv.refl _)
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun o _ => by show normSq (against (o ∘ (Equiv.swap s t).symm) _) ^ 2 = _; rw [Equiv.symm_swap, against_swap]
  · simp only [against_standing]
    have a := right_ones d fun z => z ^ 2; have b := all_ones d fun z => z ^ 2
    have c : ∑ o : Fin 3 → ZMod 4, ((∑ a, (whole2 (o a)).1) ^ 2 + (∑ a, (whole2 (o a)).2) ^ 2) ^ 2 = 3840 := by decide +kernel
    beta_reduce at a b; rw [c] at b
    have a' : ∑ j : ZMod 4, (((∑ i, (whole2 ((d i + j) - d i)).1) ^ 2 + (∑ i, (whole2 ((d i + j) - d i)).2) ^ 2 : ℤ) : ℝ) ^ 2 = 1296 := by exact_mod_cast a.trans (by norm_num)
    have b' : ∑ o : Fin 3 → ZMod 4, (((∑ i, (whole2 (o i - d i)).1) ^ 2 + (∑ i, (whole2 (o i - d i)).2) ^ 2 : ℤ) : ℝ) ^ 2 = 3840 := by exact_mod_cast b
    rw [a', b']; norm_num

omit [Movers] in
/-- **And the limit is reached.** With the pairs there is a question that names them rightly in 3 cases of 16 -/
theorem the_limit_is_reached : ∃ Q : Question 3 (Fin 3 → ZMod 4), ∀ d, (∑ j : ZMod 4, (Q.answer fun a => d a + j).often (standing d)) / ∑ o, (Q.answer o).often (standing d) = 3 / 16 := by
  refine ⟨⟨fun o => along fun a => back (o a), fun s F => ?_, fun s t F => ?_⟩, fun d => ?_⟩
  · let e : (Fin 3 → ZMod 4) ≃ (Fin 3 → ZMod 4) := ⟨fun o => Function.update o s (o s + 1), fun o => Function.update o s (o s - 1), fun o => by simp, fun o => by simp⟩
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun o _ => by show normSq (against (Function.update o s (o s + 1)) _) = normSq (against o F); rw [against_step]
  · let e : (Fin 3 → ZMod 4) ≃ (Fin 3 → ZMod 4) := (Equiv.swap s t).arrowCongr (Equiv.refl _)
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun o _ => by show normSq (against (o ∘ (Equiv.swap s t).symm) _) = normSq (against o F); rw [Equiv.symm_swap, against_swap]
  · show (∑ j : ZMod 4, normSq (against (fun a => d a + j) (standing d))) / ∑ o, normSq (against o (standing d)) = 3 / 16
    simp only [against_standing]
    have a := right_ones d fun z => z; have b := all_ones d fun z => z
    have c : ∑ o : Fin 3 → ZMod 4, ((∑ a, (whole2 (o a)).1) ^ 2 + (∑ a, (whole2 (o a)).2) ^ 2) = 384 := by decide +kernel
    beta_reduce at a b; rw [c] at b
    have a' : ∑ j : ZMod 4, (((∑ i, (whole2 ((d i + j) - d i)).1) ^ 2 + (∑ i, (whole2 ((d i + j) - d i)).2) ^ 2 : ℤ) : ℝ) = 72 := by exact_mod_cast a.trans (by norm_num)
    have b' : ∑ o : Fin 3 → ZMod 4, (((∑ i, (whole2 (o i - d i)).1) ^ 2 + (∑ i, (whole2 (o i - d i)).2) ^ 2 : ℤ) : ℝ) = 384 := by exact_mod_cast b
    rw [a', b']; norm_num

/-! ## Without the cancelling -/

/-- the pairs of a moment of the first strip and a moment of the second at which the second stands `k` steps on -/
def pairsAt (k : Fin 4) (F : List (Place 2)) : ℕ := ∑ x : Bool × Bool, F.count (0, x) * F.count (1, turn^[k.val] x)

omit [Movers] in
/-- **Nor can it be left out that two that cancel leave nothing.** Count the pairs of moments, one of each strip, at which the second stands so many steps on. This keeps every condition but that one, the pairs too. And for an occupant that has had one moment at each strip it tells for certain how they stand -/
theorem without_the_cancelling :
    (∀ k F G, F.Perm G → pairsAt k F = pairsAt k G) ∧ (∀ k F, pairsAt k (allOn F) = pairsAt k F) ∧ (∀ k, pairsAt k [] = 0) ∧
    (∀ k A B C, pairsAt k (A ++ B ++ C) + pairsAt k A + pairsAt k B + pairsAt k C = pairsAt k (A ++ B) + pairsAt k (A ++ C) + pairsAt k (B ++ C)) ∧
    (∀ s F, ∑ k, pairsAt k (oneOn s F) = ∑ k, pairsAt k F) ∧ (∀ s t F, ∑ k, pairsAt k (swapped s t F) = ∑ k, pairsAt k F) ∧
    (∀ (j k : Fin 4) (x : Bool × Bool), pairsAt j [(0, x), (1, turn^[k.val] x)] = if j = k then 1 else 0) ∧
    pairsAt 0 [(0, (true, true)), (1, (true, true)), (0, (true, true)), (0, turn (turn (true, true)))] ≠ pairsAt 0 [(0, (true, true)), (1, (true, true))] := by
  have three : ∀ x : Bool × Bool, turn (turn (turn (turn x))) = x := by decide
  have inj : Function.Injective turn := by decide
  have total : ∀ F, ∑ k, pairsAt k F = (∑ x, F.count (0, x)) * ∑ x, F.count (1, x) := fun F => by
    simp only [pairsAt, Fin.sum_univ_four, Fintype.sum_prod_type, Fintype.sum_bool, turn, Function.iterate_succ, Function.iterate_zero, Function.comp, id, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, Bool.not_true, Bool.not_false]
    ring
  have moved : ∀ (g : Fin 2 → Bool) (F : List (Place 2)) (a : Fin 2), ∑ x, (F.map fun m => if g m.1 then (m.1, turn m.2) else m).count (a, x) = ∑ x, F.count (a, x) := fun g F a => by
    have hf : Function.Injective fun m : Place 2 => if g m.1 then (m.1, turn m.2) else m := by
      rintro ⟨b, x⟩ ⟨c, y⟩ h
      by_cases hb : g b <;> by_cases hc : g c <;> simp only [hb, hc, if_true, if_false, Bool.false_eq_true] at h
      · obtain ⟨rfl, e⟩ := Prod.mk.inj h; rw [inj e]
      · obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact absurd hb hc
      · obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact absurd hc hb
      · exact h
    by_cases ha : g a
    · have e : ∀ x, (F.map fun m => if g m.1 then (m.1, turn m.2) else m).count (a, turn x) = F.count (a, x) := fun x => by
        have := List.count_map_of_injective F _ hf (a, x); simpa [ha] using this
      have t := fun x : Bool × Bool => e (turn (turn (turn x))); simp only [three] at t
      rw [Finset.sum_congr rfl fun x _ => t x]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, turn, Bool.not_true, Bool.not_false]; ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      have := List.count_map_of_injective F _ hf (a, x); simpa [ha] using this
  refine ⟨fun k F G h => ?_, fun k F => ?_, fun k => by simp [pairsAt], fun k A B C => ?_, fun s F => ?_, fun s t F => ?_, by decide, by decide⟩
  · simp only [pairsAt, h.count_eq]
  · have hf : Function.Injective fun m : Place 2 => (m.1, turn m.2) := by
      rintro ⟨b, x⟩ ⟨c, y⟩ h; exact Prod.ext (Prod.mk.inj h).1 (inj (Prod.mk.inj h).2)
    have e : ∀ a x, (allOn F).count (a, turn x) = F.count (a, x) := fun a x => List.count_map_of_injective F _ hf (a, x)
    have t := fun a (x : Bool × Bool) => e a (turn (turn (turn x))); simp only [three] at t
    unfold pairsAt; simp only [t]
    fin_cases k <;> simp only [Fintype.sum_prod_type, Fintype.sum_bool, turn, Function.iterate_succ, Function.iterate_zero, Function.comp, id, Bool.not_true, Bool.not_false] <;> ring
  · simp only [pairsAt, List.count_append, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [total, total]
    have := moved (fun b => decide (b = s)) F; simp only [decide_eq_true_eq] at this
    show (∑ x, (F.map fun m => if m.1 = s then (m.1, turn m.2) else m).count (0, x)) * _ = _
    rw [this 0]; congr 1; exact this 1
  · rw [total, total]
    have e : ∀ a x, (swapped s t F).count (Equiv.swap s t a, x) = F.count (a, x) := fun a x =>
      List.count_map_of_injective F (fun m : Place 2 => (Equiv.swap s t m.1, m.2)) (by rintro ⟨b, x⟩ ⟨c, y⟩ h; exact Prod.ext ((Equiv.swap s t).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2) (a, x)
    have t' := fun a x => e (Equiv.swap s t a) x; simp only [Equiv.swap_apply_self] at t'
    simp only [t']
    fin_cases s <;> fin_cases t <;> simp [mul_comm]

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.what_a_record_fixes
#print axioms Minimal.Stages.Own.superposition
#print axioms Minimal.Stages.Own.without_the_pairs
#print axioms Minimal.Stages.Own.the_limit_is_reached
#print axioms Minimal.Stages.Own.without_the_cancelling
