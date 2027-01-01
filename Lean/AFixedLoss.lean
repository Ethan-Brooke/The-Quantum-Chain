/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsUndone

/-!
**What a trace would look like in an experiment.**
By `one_number_and_one_experiment` one number `u` settles the shares of every run: `u` parts go by the squares of the amplitudes, and the rest by the number of moments (`partly`). Here is what that says of a system with two strips.
1. At a half-silvered mirror both strips come to have equally many moments (`mirror_evens`), and nothing done afterwards changes that (`stays_even`). So from the first mirror on, the rest is one half at each strip, however long the run goes on (`fixed_loss`). A trace of this kind takes away the same amount after two mirrors as after thirty thousand. A disturbance that comes again at every step adds up instead.
2. Let one pulse carry the system from the strip `0` to the strip `1`, in steps of any number, each of which leaves at least as many moments as it carries across. Then the strip `0` still has at least half of the moments (`stays_ahead`). If the squares are nought there, the system is found there with a share of at least `(1 - u) / 2` (`wrong_place`). So `1 - u` is at most twice the share of wrong answers.
3. Three slits don't show it (`three_slits_dont_show_it`). The numbers of moments add, so Sorkin's sum is nought for them too, whatever `u` is.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Loss
open Simple (turn val)
open Back (splitter partly)

theorem stays_even {n : ℕ} (F : List (Doing n)) (x : Runs n) (l : ℕ) (h : ∀ s, (x s).length = l) (s : Fin n) : (allOf F x s).length = F.length * l := by
  rw [moments_of, List.map_congr_left (g := fun _ => l) fun P _ => h _]; simp

theorem mirror_evens (x : Runs 2) (s : Fin 2) : (allOf (splitter 0 1) x s).length = (x 0).length + (x 1).length := by
  rw [moments_of]; fin_cases s <;> simp [splitter, add_comm]

theorem balls_even (x : Runs 2) (l : ℕ) (l0 : 0 < l) (h : ∀ s, (x s).length = l) (o : Fin 2) : balls x o = 1 / 2 := by
  have : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l0.ne'
  unfold balls; rw [Fin.sum_univ_two, h, h, h]; push_cast; field_simp; norm_num

/-- from the first mirror on the loss is the same, whatever follows -/
theorem fixed_loss (u : ℝ) (x : Runs 2) (hx : x 0 ≠ [] ∨ x 1 ≠ []) (F : List (Doing 2)) (hF : F ≠ []) (o : Fin 2) :
    partly u (allOf F (allOf (splitter 0 1) x)) o = (1 - u) / 2 + u * shares (allOf F (allOf (splitter 0 1) x)) o := by
  have l0 : 0 < (x 0).length + (x 1).length := by
    rcases hx with h | h <;> have := List.length_pos_iff.2 h <;> omega
  unfold partly
  rw [balls_even _ _ (Nat.mul_pos (List.length_pos_iff.2 hF) l0) (stays_even F _ _ (mirror_evens x)) o]; ring

/-- the processes of `F` that carry a moment across, and those that leave it -/
def across (F : List (Doing 2)) : ℕ := (F.filter fun P => P.src 0 = 1).length
def staying (F : List (Doing 2)) : ℕ := (F.filter fun P => ¬ P.src 0 = 1).length

theorem moments_two (F : List (Doing 2)) (x : Runs 2) :
    (allOf F x 0).length = staying F * (x 0).length + across F * (x 1).length ∧ (allOf F x 1).length = staying F * (x 1).length + across F * (x 0).length := by
  have two : ∀ i : Fin 2, ¬ i = 1 → i = 0 := by decide
  simp only [moments_of]
  induction F with
  | nil => simp [across, staying]
  | cons P F ih =>
    have ne : P.src 0 ≠ P.src 1 := fun e => absurd (P.src.injective e) (by decide)
    by_cases h : P.src 0 = 1
    · have h1 : P.src 1 = 0 := two _ fun e => ne (h.trans e.symm)
      simp only [List.map_cons, List.sum_cons, across, staying, List.filter_cons, h, h1] at *
      simp only [not_true, decide_true, decide_false, if_true, List.length_cons] at *
      constructor <;> [rw [ih.1]; rw [ih.2]] <;> simp <;> ring
    · have h0 := two _ h
      have h1 : P.src 1 = 1 := by by_contra g; exact ne (h0.trans (two _ g).symm)
      simp only [List.map_cons, List.sum_cons, across, staying, List.filter_cons, h0, h1] at *
      constructor <;> [rw [ih.1]; rw [ih.2]] <;> simp <;> ring

/-- a pulse in steps `Fs`, one after another -/
def pulse (Fs : List (List (Doing 2))) (x : Runs 2) : Runs 2 := Fs.foldl (fun y F => allOf F y) x

theorem stays_ahead (Fs : List (List (Doing 2))) (h : ∀ F ∈ Fs, across F ≤ staying F) (x : Runs 2) (hx : (x 1).length ≤ (x 0).length) :
    (pulse Fs x 1).length ≤ (pulse Fs x 0).length := by
  induction Fs generalizing x with
  | nil => exact hx
  | cons F Fs ih =>
    refine ih (fun G hG => h G (List.mem_cons_of_mem _ hG)) _ ?_
    obtain ⟨m0, m1⟩ := moments_two F x
    have := h F List.mem_cons_self
    rw [m0, m1]; nlinarith [Nat.mul_le_mul this hx, mul_le_mul_of_nonneg_left hx (Nat.zero_le (across F))]

/-- the share at the strip that the pulse should have emptied is at least half of the loss -/
theorem wrong_place (u : ℝ) (u1 : u ≤ 1) (Fs : List (List (Doing 2))) (h : ∀ F ∈ Fs, across F ≤ staying F) (x : Runs 2) (hx : (x 1).length ≤ (x 0).length)
    (left : pulse Fs x 0 ≠ []) (gone : comesTo (pulse Fs x 0) = 0) : (1 - u) / 2 ≤ partly u (pulse Fs x) 0 := by
  have le := stays_ahead Fs h x hx
  have p : (0 : ℝ) < (pulse Fs x 0).length := Nat.cast_pos.2 (List.length_pos_iff.2 left)
  have le' : ((pulse Fs x 1).length : ℝ) ≤ (pulse Fs x 0).length := Nat.cast_le.2 le
  have q : (0 : ℝ) ≤ (pulse Fs x 1).length := Nat.cast_nonneg _
  have half : 1 / 2 ≤ balls (pulse Fs x) 0 := by
    unfold balls; rw [Fin.sum_univ_two]; push_cast; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have none : shares (pulse Fs x) 0 = 0 := by unfold shares; rw [gone]; simp
  unfold partly; rw [none]; nlinarith

/-- three slits: the amplitudes `a b c` and the numbers of moments `k l m` that reach one place from each; `T` and `L` are the totals of the source -/
theorem three_slits_dont_show_it (u T L k l m : ℝ) (a b c : ℂ) :
    let f := fun (q : ℝ) (z : ℂ) => (1 - u) * (q / L) + u * (normSq z / T)
    f (k + l + m) (a + b + c) - f (k + l) (a + b) - f (k + m) (a + c) - f (l + m) (b + c) + f k a + f l b + f m c = 0 := by
  simp only [normSq_apply, add_re, add_im]; ring

end Minimal.Stages.Own.Two.Loss
section
open Minimal.Stages.Own.Two.Loss
#print axioms fixed_loss
#print axioms wrong_place
#print axioms three_slits_dont_show_it
end
