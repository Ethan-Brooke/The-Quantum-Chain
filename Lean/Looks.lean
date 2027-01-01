/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NoWhen

/-!
**Who can look, and how much.**
1. Steps and exchanges never look at a bit. So no clock of the page goes on or stands still by how another ring stands. Only a record looks.
2. A counter that looked without recording would tell the four relative places of a pair for certain. Quantum theory lets no measurement of one pair do better than one half.
3. A lead. Let a record stop only what it shows, and let the rest of that ring run on. Then one record of each ring of a pair gives quantum theory's shares, and further records add nothing: one half again.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.When
open Simple (turn val Step)
variable {n : ℕ}

/-- **1. Nothing looks but a record.** Whatever run it is, where each strip comes from and how far it is stepped are settled without looking at any reading -/
theorem nothing_looks [Movers] (w : Run n) : ∃ (σ : Equiv.Perm (Fin n)) (k : Fin n → ℕ), ∀ x a, run w x a = turn^[k a] (x (σ a)) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨1, fun _ => 0, fun x a => rfl⟩
  | append_singleton w s ih =>
    obtain ⟨σ, k, h⟩ := ih
    have e : ∀ x, run (w ++ [s]) x = Simple.step (Movers.mv n) s (run w x) := fun x => by simp [run, Simple.steps]
    rcases s with b | c
    · refine ⟨σ, fun a => if a = b then k a + 1 else k a, fun x a => ?_⟩
      rw [e, Simple.step]
      by_cases q : a = b
      · subst q; simp [Function.iterate_succ_apply', h]
      · simp [q, h]
    · exact ⟨(Movers.mv n c).trans σ, fun a => k (Movers.mv n c a), fun x a => by rw [e]; exact h x (Movers.mv n c a)⟩

/-- so no run steps one strip according to how another stands -/
theorem no_tick [Movers] (w : Run n) (a b : Fin n) (hab : a ≠ b) : ¬ ∀ x, run w x a = x a ∧ run w x b = if (x a).1 then turn (x b) else x b := by
  intro h
  obtain ⟨σ, k, e⟩ := nothing_looks w
  by_cases q : σ b = b
  · have r : ∀ v, run w (fun c => if c = a then (v, true) else (true, true)) b = turn^[k b] (true, true) := fun v => by
      rw [e, q]; simp [hab.symm]
    have t := (h fun c => if c = a then (true, true) else (true, true)).2
    have f := (h fun c => if c = a then (false, true) else (true, true)).2
    rw [r true] at t; rw [r false, t] at f
    simp [hab.symm, turn] at f
  · have r : ∀ v, run w (fun c => if c = b then v else (false, false)) b = turn^[k b] (false, false) := fun v => by
      rw [e]; simp [q]
    have t := (h fun c => if c = b then (true, true) else (false, false)).2
    have f := (h fun c => if c = b then (false, false) else (false, false)).2
    rw [r] at t f; rw [t] at f
    simp [hab] at f

/-- **2. A counter would be too sharp.** If the clocks could count without a record, they would tell any two readings of one pair apart, at one moment -/
theorem a_counter_is_sharp (hn : 0 < n) (x y : Reading n) : (∀ e, total e [x] = total e [y]) ↔ x = y := by
  rw [clocks_tell_it_all hn]
  constructor
  · rintro ⟨h, -⟩
    have : vec x = vec y := by simpa [num] using h
    funext a
    have v := congrFun this a
    simp only [vec] at v
    generalize x a = p at v ⊢; generalize y a = q at v ⊢
    rcases p with ⟨p, q'⟩; rcases q with ⟨r, s⟩
    have h1 := congrArg Complex.re v; have h2 := congrArg Complex.im v
    cases p <;> cases q' <;> cases r <;> cases s <;> first | rfl | (exfalso; simp [val] at h1 h2; try linarith)
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- how a positive matrix `Bᴴ * B` reads a unit vector is no more than its trace -/
theorem no_more_than_trace {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℂ) (hu : ∑ a, ‖u a‖ ^ 2 = 1) : (star u ⬝ᵥ (Bᴴ * B) *ᵥ u).re ≤ (Bᴴ * B).trace.re := by
  have l : (star u ⬝ᵥ (Bᴴ * B) *ᵥ u).re = ∑ i, ‖(B *ᵥ u) i‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have t : (Bᴴ * B).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [l, t]
  refine Finset.sum_le_sum fun i _ => ?_
  have a : ‖(B *ᵥ u) i‖ ≤ ∑ j, ‖B i j‖ * ‖u j‖ := by
    rw [Matrix.mulVec, dotProduct]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
  calc ‖(B *ᵥ u) i‖ ^ 2 ≤ (∑ j, ‖B i j‖ * ‖u j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖B i j‖ ^ 2) * ∑ j, ‖u j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hu, mul_one]

/-- **and quantum theory allows one half.** Four states of one pair, each as likely, and any measurement that names one of them: it is right at most half the time -/
theorem at_most_half (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (one : ∑ k, (B k)ᴴ * B k = 1) (u : Fin 4 → Fin 2 → ℂ) (hu : ∀ k, ∑ a, ‖u k a‖ ^ 2 = 1) :
    ∑ k, (1 / 4 : ℝ) * (star (u k) ⬝ᵥ ((B k)ᴴ * B k) *ᵥ u k).re ≤ 1 / 2 := by
  have t : ∑ k, ((B k)ᴴ * B k).trace.re = 2 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, one, Matrix.trace_one]; simp
  calc _ ≤ ∑ k, (1 / 4 : ℝ) * ((B k)ᴴ * B k).trace.re := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (no_more_than_trace _ _ (hu k)) (by norm_num)
    _ = 1 / 2 := by rw [← Finset.mul_sum, t]; norm_num

/-! ## 3. A lead: a record stops what it shows, and the rest runs on -/

/-- the four places of a strip -/
def place (k : Fin 4) : Bool × Bool := turn^[k.val] (true, true)
/-- the pair in its own run: both strips go round together, the second `d` quarters ahead -/
def pair (d g : Fin 4) : (Bool × Bool) × (Bool × Bool) := (place g, place (g + d))

/-- of the four moments of the pair's own run, how many have the first outputs alike, and how many have the first output of the one like the second of the other. As parts of four: 1, 1/2, 0, 1/2 and 1/2, 0, 1/2, 1 or the other way round -/
theorem alike_in_the_run : (∀ d : Fin 4, (Finset.univ.filter fun g : Fin 4 => (pair d g).1.1 = (pair d g).2.1).card = ![4, 2, 0, 2] d) ∧
    (∀ d : Fin 4, (Finset.univ.filter fun g : Fin 4 => (pair d g).1.2 = (pair d g).2.2).card = ![4, 2, 0, 2] d) ∧
    ((∀ d : Fin 4, (Finset.univ.filter fun g : Fin 4 => (pair d g).1.1 = (pair d g).2.2).card = ![2, 0, 2, 4] d) ∨
     (∀ d : Fin 4, (Finset.univ.filter fun g : Fin 4 => (pair d g).1.1 = (pair d g).2.2).card = ![2, 4, 2, 0] d)) := by decide

/-- these are the shares of quantum theory for one pair -/
theorem as_quantum (d : Fin 4) : ((![4, 2, 0, 2] d : ℕ) : ℝ) / 4 = ‖(1 : ℂ) + I ^ d.val‖ ^ 2 / 4 := by
  rw [← Complex.normSq_eq_norm_sq]
  fin_cases d <;> simp [Complex.normSq_apply, pow_succ] <;> norm_num

/-- **as the page is now, one run tells the place for certain:** all four outputs at one moment show how far the second is ahead -/
theorem now_it_is_certain : ∀ d g d' g' : Fin 4, pair d g = pair d' g' → d = d' := by decide

/-- one output of a strip, the first or the second -/
def one (i : Bool) (p : Bool × Bool) : Bool := if i then p.1 else p.2
/-- all four outputs of the pair. One output of each strip is drawn at one moment, `i` of the one and `j` of the other. A ring that has a record of one output runs on between the two places that are left: its other output is then found marked at one of them and not at the other -/
def seen (i j : Bool) (d : Fin 4) (m : Fin 4 × Bool × Bool) : Bool × Bool × Bool × Bool := (one i (pair d m.1).1, one j (pair d m.1).2, m.2.1, m.2.2)

/-- **then all four outputs together tell no more than quantum theory lets them.** Name a place for each answer as you like. Of the 64 cases, at most 32 come out right -/
theorem half_again (i j : Bool) (name : Bool × Bool × Bool × Bool → Fin 4) : (Finset.univ.filter fun c : Fin 4 × (Fin 4 × Bool × Bool) => name (seen i j c.1 c.2) = c.1).card ≤ 32 := by
  have two : ∀ (i j : Bool) (d : Fin 4) (o : Bool × Bool × Bool × Bool), (Finset.univ.filter fun m => seen i j d m = o).card ≤ 2 := by decide
  refine (Finset.card_le_mul_card_image_of_maps_to (f := fun c => seen i j c.1 c.2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) 2 fun o _ => ?_).trans (by decide)
  refine (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun m => seen i j (name o) m = o) Prod.snd ?_ ?_).trans (two i j (name o) o)
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
    obtain ⟨h1, h2⟩ := hc
    have : name o = c.1 := by rw [← h2]; exact h1
    rw [this]; exact h2
  · intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
    have : c.1 = c'.1 := by rw [← hc.1, ← hc'.1, hc.2, hc'.2]
    exact Prod.ext this h
end Minimal.Stages.When
#print axioms Minimal.Stages.When.no_tick
#print axioms Minimal.Stages.When.a_counter_is_sharp
#print axioms Minimal.Stages.When.at_most_half
#print axioms Minimal.Stages.When.alike_in_the_run
#print axioms Minimal.Stages.When.now_it_is_certain
#print axioms Minimal.Stages.When.as_quantum
#print axioms Minimal.Stages.When.half_again
