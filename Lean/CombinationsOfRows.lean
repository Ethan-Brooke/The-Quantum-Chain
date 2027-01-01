/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import TheRowsAddUp

/-!
# Combinations of rows

This file contains the steps from which `WhateverIsDoneBetween.lean` proves that a page does not occur at a strip where
its amplitude is zero.

* `val_scale`: if a row is normalized by a number that is `t` times as large, its relative frequency is divided by `t²`.
* `kept_apart`: let the last question have been put at the strip `c`. For a row whose entry at `c` is zero, the statement
  reduces to the course before this question.
* `at_c_alone`: if a page has no way at the strip `c`, then a row that consists of `c` alone has the relative frequency
  zero for this page.
* `put_together`: let a row be the sum of a row that consists of `c` alone and of a second row. If both have the relative
  frequency zero for a page, in every multiple and every normalization that occurs, then so does the sum.
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Minimal.Stages.Own (Doing sums num G num_mul num_add num_zero num_sum num_nat num_steps)
open Classical

variable {n m : ℕ}

/-! ## Complete systems that contain a given row -/

/-- The remainder of the strip `s` after projection on the row `r`, rescaled to Gaussian integers. -/
def over (r : Fin n → G) (s : Fin n) : Fin n → G := fun a => (if a = s then ((size r : ℤ) : G) else 0) - star (r s) * r a

theorem size_is' (r : Fin n → G) : ∑ a, star (r a) * r a = ((size r : ℤ) : G) := by
  rw [← size_is]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem sum_over (r : Fin n → G) : ∑ s, outer (over r s) = (((size r : ℤ) : G) * ((size r : ℤ) : G)) • (1 : Matrix (Fin n) (Fin n) G) - ((size r : ℤ) : G) • outer r := by
  ext1 a b
  rw [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  have sA : star ((size r : ℤ) : G) = ((size r : ℤ) : G) := by simp
  have e : ∀ s, outer (over r s) a b = (if a = s then (if b = s then ((size r : ℤ) : G) * ((size r : ℤ) : G) else 0) else 0) - (if a = s then ((size r : ℤ) : G) * (star (r s) * r b) else 0)
      - (if b = s then ((size r : ℤ) : G) * (r s * star (r a)) else 0) + star (r s) * r s * (star (r a) * r b) := fun s => by
    simp only [outer, over, star_sub, star_mul', star_star]
    split_ifs <;> simp only [sA, star_zero] <;> ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, size_is']
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_eq_mul, outer]
  by_cases q : a = b
  · subst q; simp; ring
  · rw [if_neg (Ne.symm q), if_neg q]; ring

theorem sum_unit (f : Fin n → G) (x : G) : ∑ s, f s • outer (unit x s) = ((norm2 x : ℤ) : G) • Matrix.diagonal f := by
  ext1 a b
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, outer, unit]
  rw [Finset.sum_eq_single a (fun s _ hs => by rw [if_neg (Ne.symm hs)]; simp) (by simp), if_pos rfl, ← star_mul_sq]
  by_cases q : a = b
  · subst q; simp; ring
  · rw [if_neg (Ne.symm q), if_neg q]; ring

theorem outer_unit (x : G) (c : Fin n) : outer (unit x c) = ((norm2 x : ℤ) : G) • outer (unit 1 c) := by
  have : unit x c = fun a => x * unit 1 c a := by funext a; simp [unit]
  rw [this, outer_smul]

/-- A multiple of the identity plus a multiple of the projection on one strip. -/
theorem diagonal_two (α β : G) (c : Fin n) : Matrix.diagonal (fun s : Fin n => α + if s = c then β else 0) = α • 1 + β • outer (unit 1 c) := by
  ext1 a b
  rw [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [outer, unit, smul_eq_mul]
  by_cases q : a = b
  · subst q; by_cases h : a = c <;> simp [h]
  · rw [if_neg q, if_neg q]
    by_cases h : a = c
    · have : ¬ b = c := fun e => q (h.trans e.symm)
      simp [h, this]
    · simp [h]

theorem size_pos' {r : Fin n → G} (h : r ≠ fun _ => 0) : 0 < size r := by
  refine lt_of_le_of_ne (size_nonneg r) fun e => h (funext fun a => norm2_zero ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm2_nonneg _).1 e.symm a (Finset.mem_univ a)
theorem size_times (x : G) (r : Fin n → G) : size (fun a => x * r a) = norm2 x * size r := by
  simp only [size, norm2_mul, Finset.mul_sum]

/-- The squared norm of a row is at most the multiplier of the operation. -/
theorem row_size {P : Matrix (Fin m) (Fin n) G} {N : ℕ} (N0 : 0 < N) (h : Pᴴ * P = (N : G) • (1 : Matrix (Fin n) (Fin n) G)) (s : Fin m) : size (P s) ≤ N := by
  let Q : Matrix (Fin m) (Fin n) G := fun i => if i = s then fun _ => 0 else P i
  refine size_le Q (P s) N0 ?_
  rw [← h, table_outer, table_outer, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have e : outer (Q s) = 0 := by simp only [Q, if_true]; exact outer_zero
  rw [e, zero_add, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i hi => by simp only [Q, if_neg (Finset.mem_erase.1 hi).1]

section
variable {b : Course n} {k : ℕ} {Y : Finset ℕ}

theorem shows_size {μ : ℕ} (μ0 : 0 < μ) {r : Fin n → G} {X : Course m} {s : Fin m} (h : Shows b μ r X s) : size r ≤ (μ * μ : ℕ) := by
  obtain ⟨d, P, x, y, N, x0, y0, t, e, f, q⟩ := h
  have px := norm2_pos x0
  have py := norm2_pos y0
  have μμ : (0 : ℤ) < μ * μ := by exact_mod_cast Nat.mul_pos μ0 μ0
  have N0 : 0 < N := by
    by_contra no
    have : N = 0 := by omega
    rw [this] at f; push_cast at f
    nlinarith [mul_pos px μμ]
  have z := row_size N0 e s
  have a1 : norm2 y * size (P s) = norm2 x * size r := by rw [← size_times, ← size_times]; congr 1; funext a; exact q a
  have a2 : norm2 x * size r ≤ norm2 x * (μ * μ) := by rw [← a1, ← f]; exact mul_le_mul_of_nonneg_left z py.le
  push_cast; exact le_of_mul_le_mul_left a2 px

theorem shows_over {μ j : ℕ} (j0 : 0 < j) {r : Fin n → G} {X : Course m} {s : Fin m} (h : Shows b (j * μ) (fun a => j * r a) X s) : Shows b μ r X s := by
  obtain ⟨d, P, x, y, N, x0, y0, t, e, f, q⟩ := h
  have jj : (j : G) ≠ 0 := by exact_mod_cast j0.ne'
  refine ⟨d, P, x * j, y, N, mul_ne_zero x0 jj, y0, t, e, ?_, fun a => by rw [q]; ring⟩
  rw [f, norm2_mul, norm2_nat]; push_cast; ring

/-- **Rescaling.** A normalization that is `t` times as large divides the relative frequency by `t²`. -/
theorem val_scale (o : Ok b k Y) {μ t : ℕ} (μ0 : 0 < μ) (t0 : 0 < t) {r : Fin n → G} (r0 : r ≠ fun _ => 0) {X : Course m} {s : Fin m} (h : Shows b μ r X s) :
    (∃ (m' : ℕ) (V : Course m') (s' : Fin m'), Shows b (t * μ) r V s') ∧ Sure fun O => val O b k Y μ r = (t * t : ℝ) * val O b k Y (t * μ) r := by
  have sp := size_pos' r0
  have sz := shows_size μ0 h
  obtain ⟨A, hA⟩ : ∃ A : ℕ, size r = A := ⟨(size r).toNat, (Int.toNat_of_nonneg sp.le).symm⟩
  rw [hA] at sz sp
  have A0 : 0 < A := by exact_mod_cast sp
  have le : A ≤ μ * μ := by exact_mod_cast sz
  have cA : ((size r : ℤ) : G) = A := by rw [hA]; simp
  let M : ℕ := A * (t * μ)
  have M0 : 0 < M := Nat.mul_pos A0 (Nat.mul_pos t0 μ0)
  let ρ1 : Option (Fin n ⊕ Fin n) → Fin n → G := fun i => i.elim (fun a => ((A * t : ℕ) : G) * r a) (Sum.elim (over r) (unit (A : G)))
  let ρ2 : Option (Fin n ⊕ Fin n) → Fin n → G := fun i => i.elim (fun a => (A : G) * r a) (Sum.elim (over r) (unit (A : G)))
  let w : ℕ → Option (Fin n ⊕ Fin n) → ℕ := fun u i => i.elim u (Sum.elim (fun _ => A * (t * t)) fun _ => (μ * μ - A) * (t * t))
  have rest : ∀ (q : Fin n → G) (u : ℕ), ∑ i, (w u i : G) • outer (i.elim q (Sum.elim (over r) (unit (A : G)))) = (u : G) • outer q + (((M * M : ℕ) : G) • 1 - ((A : G) * A * (t * t)) • outer r) := fun q u => by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    congr 1
    simp only [w, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.smul_sum, sum_over, sum_unit (fun _ => (((μ * μ - A) * (t * t) : ℕ) : G)) (A : G), cA]
    have : Matrix.diagonal (fun _ : Fin n => (((μ * μ - A) * (t * t) : ℕ) : G)) = (((μ : G) * μ - A) * (t * t)) • (1 : Matrix (Fin n) (Fin n) G) := by
      rw [Matrix.smul_one_eq_diagonal]; congr 1; funext _; rw [Nat.cast_mul, Nat.cast_sub le]; push_cast; ring
    rw [this, norm2_nat]
    simp only [M]; push_cast; module
  have f1 := val_frame o M0 ρ1 (w 1) (by
    rw [show (fun i => ((w 1 i : ℕ) : G) • outer (ρ1 i)) = fun i => (w 1 i : G) • outer (i.elim (fun a => ((A * t : ℕ) : G) * r a) (Sum.elim (over r) (unit (A : G)))) from rfl, rest, outer_smul, norm2_nat]
    push_cast; module)
  have f2 := val_frame o M0 ρ2 (w (t * t)) (by
    rw [show (fun i => ((w (t * t) i : ℕ) : G) • outer (ρ2 i)) = fun i => (w (t * t) i : G) • outer (i.elim (fun a => (A : G) * r a) (Sum.elim (over r) (unit (A : G)))) from rfl, rest, outer_smul, norm2_nat]
    push_cast; module)
  obtain ⟨m', V, s', hV⟩ := f2.1 none (Nat.mul_pos t0 t0).ne'
  have hV' : Shows b (t * μ) r V s' := shows_over A0 hV
  have h1 : Shows b M (ρ1 none) X s := by
    have := shows_times h (j := A * t) (Nat.mul_pos A0 t0)
    rw [show A * t * μ = M by simp only [M]; ring] at this; exact this
  refine ⟨⟨m', V, s', hV'⟩, ?_⟩
  refine (((val_is o μ0 h).and (val_is o M0 h1)).and (((val_is o (Nat.mul_pos t0 μ0) hV').and (val_is o M0 hV)).and (f1.2.and f2.2))).mono fun O _ a => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := a
  rw [Fintype.sum_option] at a5 a6
  have e : ∑ i : Fin n ⊕ Fin n, (w 1 (some i) : ℝ) * val O b k Y M (ρ1 (some i)) = ∑ i : Fin n ⊕ Fin n, (w (t * t) (some i) : ℝ) * val O b k Y M (ρ2 (some i)) := rfl
  have w1 : (w 1 none : ℝ) = 1 := by simp [w]
  have w2 : (w (t * t) none : ℝ) = t * t := by simp [w]
  rw [e, w1] at a5; rw [w2] at a6
  rw [← a1, a2, ← a3, a4]; linarith
/-! ## Rows after a question -/

theorem tally_off {p : Act n} {Z : Finset ℕ} (h : ¬ Z ⊆ ids p) (c : Fin n) : tally (draw p) Z c = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  have : ¬ (w.yes = Z ∧ w.strip = c) := fun e => h (e.1 ▸ yes_in p w hw)
  exact if_neg this

theorem tally_asked (X : Course m) {j : ℕ} (hj : j ∉ ids (act X)) (d u : Fin m) (Z : Finset ℕ) : tally (draw (act (X.ask j d))) Z u =
    if j ∈ Z then (if u = d then tally (draw (act X)) (Z.erase j) u else 0) else if u = d then 0 else tally (draw (act X)) Z u := by
  have f := fun (w : Way m) (hw : w ∈ draw (act X)) (x : j ∈ w.yes) => hj (yes_in _ w hw x)
  by_cases h : j ∈ Z
  · rw [if_pos h]
    have := (tally_ask j d (draw (act X)) f (Y := Z.erase j) (by simp) u).1
    rw [Finset.insert_erase h] at this
    refine this.trans ?_
    by_cases q : u = d
    · subst q; simp
    · simp [q]
  · rw [if_neg h]; exact (tally_ask j d (draw (act X)) f h u).2

theorem pageShare_mono {O : Occupant} {p : Course n} {Q Q' : Finset ℕ → Prop} (h : ∀ x, O.Does p x → Q (O.page x) → Q' (O.page x)) : pageShare O p Q ≤ pageShare O p Q' := by
  have := O.finite
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.card_le_card_of_injective (fun x : {x // O.Does p x ∧ Q (O.page x)} => (⟨x.1, x.2.1, h x.1 x.2.1 x.2.2⟩ : {x // O.Does p x ∧ Q' (O.page x)})) fun a b e => Subtype.ext (by simpa using e)

/-- If a page has the relative frequency zero, it does not occur with a further answer. -/
theorem hit_none {X : Course m} (o : Ok X k Y) (s : Fin m) : Sure fun O => (pageShare O X fun Z => Z = Y) = 0 → hit O X k s Y = 0 :=
  (hit_add o).mono fun O _ a z => by
    rw [z] at a
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hit_nonneg _ _ _ _ _).1 a s (Finset.mem_univ s)

variable {j : ℕ} {c : Fin n}

/-- **A row that does not contain the strip of the last question.** If the row annihilates the amplitudes of the page
before that question, and if the theorem holds for the course before it (`zero`), then the page does not occur at the
strip. -/
theorem kept_apart (o : Ok (b.ask j c) k Y) (hj : j ∉ ids (act b)) {μ : ℕ} (μ0 : 0 < μ) {r : Fin n → G} (r0 : r ≠ fun _ => 0) (rc : r c = 0) {X : Course m} {s : Fin m}
    (h : Shows (b.ask j c) μ r X s)
    (zero : j ∉ Y → ∀ {m' : ℕ} (V : Course m') (s' : Fin m') (M : ℕ) (v : Fin n → G), 0 < M → Shows b M v V s' → ∑ a, num (v a) * tally (draw (act b)) Y a = 0 → Sure fun O => hit O V k s' Y = 0)
    (z : ∑ a, num (r a) * tally (draw (act b)) Y a = 0) : Sure fun O => hit O X k s Y = 0 := by
  have sp := size_pos' r0
  have sz := shows_size μ0 h
  obtain ⟨A, hA⟩ : ∃ A : ℕ, size r = A := ⟨(size r).toNat, (Int.toNat_of_nonneg sp.le).symm⟩
  rw [hA] at sz sp
  have A0 : 0 < A := by exact_mod_cast sp
  have le : A ≤ μ * μ := by exact_mod_cast sz
  have cA : ((size r : ℤ) : G) = A := by rw [hA]; simp
  let M : ℕ := A * μ
  have M0 : 0 < M := Nat.mul_pos A0 μ0
  let ρ : Option (Fin n ⊕ Fin n) → Fin n → G := fun i => i.elim (fun a => (A : G) * r a) (Sum.elim (over r) (unit (A : G)))
  let w : Option (Fin n ⊕ Fin n) → ℕ := fun i => i.elim 1 (Sum.elim (fun s => if s = c then 0 else A) fun s => if s = c then 0 else μ * μ - A)
  have oc : over r c = unit (A : G) c := by funext a; simp [over, unit, rc, cA]
  have hw : outer (unit (M : G) c) + ∑ i, (w i : G) • outer (ρ i) = ((M * M : ℕ) : G) • 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have s1 : ∑ x, (w (some (.inl x)) : G) • outer (ρ (some (.inl x))) = (A : G) • ((((A : G) * A) • 1 - (A : G) • outer r) - ((A : G) * A) • outer (unit 1 c)) := by
      rw [← cA, ← sum_over, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase (a := c) Finset.univ (fun s => outer (over r s)) (Finset.mem_univ c)]
      rw [show outer (over r c) = (((size r : ℤ) : G) * ((size r : ℤ) : G)) • outer (unit 1 c) by rw [oc, outer_unit, norm2_nat, cA]; push_cast; rfl, add_sub_cancel_left, Finset.smul_sum]
      have : (w (some (.inl c)) : G) • outer (ρ (some (.inl c))) = 0 := by simp [w]
      rw [this, zero_add]
      exact Finset.sum_congr rfl fun x hx => by simp [w, ρ, (Finset.mem_erase.1 hx).1, cA]
    have s2 : ∑ x, (w (some (.inr x)) : G) • outer (ρ (some (.inr x))) = ((A : G) * A * ((μ : G) * μ - A)) • ((1 : Matrix (Fin n) (Fin n) G) - outer (unit 1 c)) := by
      have e : ∀ x, (w (some (.inr x)) : G) • outer (ρ (some (.inr x))) = (((μ : G) * μ - A) + if x = c then -((μ : G) * μ - A) else 0) • outer (unit (A : G) x) := fun x => by
        by_cases q : x = c
        · simp [w, q]
        · simp only [w, ρ, Option.elim_some, Sum.elim_inr, if_neg q, add_zero]; rw [Nat.cast_sub le]; push_cast; rfl
      rw [Finset.sum_congr rfl fun x _ => e x, sum_unit, diagonal_two, norm2_nat]; push_cast; module
    have s0 : (w none : G) • outer (ρ none) = ((A : G) * A) • outer r := by
      show ((1 : ℕ) : G) • outer (fun a => (A : G) * r a) = _
      rw [outer_smul, norm2_nat]; push_cast; rw [one_smul]
    rw [s0, s1, s2, outer_unit, norm2_nat]
    simp only [M]; push_cast; module
  obtain ⟨m', V, d, e, kV, ei, ed, ⟨P, L, N, L0, tP, PP, f, p1, p2⟩, -⟩ := built b c M0 ρ w hw
  let s' := e ⟨none, ⟨0, one_pos⟩⟩
  have sd : s' ≠ d := ed _
  obtain ⟨X', dX', eX'⟩ := kV.asked j
  have hjV : j ∉ ids (act V) := by rw [kV.done.names]; exact hj
  have Pd : ∀ a, a ≠ c → P d a = 0 := fun a ha => by rw [p2]; simp [unit, ha]
  have Pc : ∀ u, u ≠ d → P u c = 0 := by
    have t := congrFun (congrFun PP c) c
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at t
    have t' : ∑ u, norm2 (P u c) = N := by
      have : ((∑ u, norm2 (P u c) : ℤ) : G) = ((N : ℤ) : G) := by
        rw [Int.cast_sum, Int.cast_natCast, ← t]; exact Finset.sum_congr rfl fun u _ => (star_mul_sq _).symm
      exact_mod_cast this
    have pd : norm2 (P d c) = N := by
      rw [p2, norm2_mul]; simp only [unit, if_true]; rw [norm2_nat]
      have : norm2 (1 : G) = 1 := by simp [norm2]
      rw [this, one_mul] at f; rw [f]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), pd] at t'
    have : ∑ u ∈ Finset.univ.erase d, norm2 (P u c) = 0 := by linarith
    exact fun u hu => norm2_zero ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm2_nonneg _).1 this u (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩))
  have tP' : Tells (b.ask j c) X' P := fun Z u => by
    rw [eX', tally_asked V hjV]
    simp only [tally_asked b hj]
    by_cases q : j ∈ Z
    · simp only [if_pos q]
      rw [Finset.sum_eq_single c (fun a _ ha => by rw [if_neg ha, mul_zero]) (by simp), if_pos rfl]
      by_cases q' : u = d
      · rw [if_pos q', tP, q', Finset.sum_eq_single c (fun a _ ha => by rw [Pd a ha, num_zero, zero_mul]) (by simp)]
      · rw [if_neg q', Pc u q', num_zero, zero_mul]
    · simp only [if_neg q]
      by_cases q' : u = d
      · rw [if_pos q', q']; symm
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases h : a = c
        · rw [if_pos h, mul_zero]
        · rw [Pd a h, num_zero, zero_mul]
      · rw [if_neg q', tP]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : a = c
        · rw [if_pos h, h, Pc u q', num_zero]; ring
        · rw [if_neg h]
  have row : ∀ a, (1 : G) * P s' a = L * ((A : G) * r a) := fun a => by rw [one_mul, p1]; rfl
  have h' : Shows (b.ask j c) M (fun a => (A : G) * r a) X' s' := ⟨dX', P, L, 1, N, L0, one_ne_zero, tP', PP, f, row⟩
  have hb : Shows b M (fun a => (A : G) * r a) V s' := ⟨kV.done, P, L, 1, N, L0, one_ne_zero, tP, PP, f, row⟩
  have oX' := dX'.ok o
  have same := same_row o M0 (shows_times h A0) h'
  by_cases q : j ∈ Y
  · -- no way at `s'` has the answer yes to `j`
    refine same.mono fun O W a => a.trans (hit_absent W oX' ?_)
    rw [eX']
    rintro ⟨v, hv, e1, e2⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show v ∈ (draw (act V)).map (askWay j d) from hv)
    have us : u.strip ≠ d := fun x => by rw [askWay, if_pos x] at e2; exact sd (e2.symm.trans x)
    rw [askWay, if_neg us] at e1
    exact hjV (yes_in _ u hu (e1 ▸ q))
  · -- the question at `s'` can be put first
    have Yb : Y ⊆ ids (act b) := fun y hy => (Finset.mem_insert.1 (o.page hy)).resolve_left fun e => q (e ▸ hy)
    have kb : k ∉ ids (act b) := fun x => o.new (Finset.mem_insert_of_mem x)
    have kj : j ≠ k := fun x => o.new (x ▸ Finset.mem_insert_self _ _)
    have ob : Ok b k Y := ⟨o.proper.1, (left_ask o.proper).1 o.left, kb, Yb⟩
    have oV := kV.done.ok ob
    have z' := zero q V s' M _ M0 hb (by
      rw [Finset.sum_congr rfl fun a _ => (by rw [num_mul, mul_assoc] : num ((A : G) * r a) * tally (draw (act b)) Y a = num (A : G) * (num (r a) * tally (draw (act b)) Y a)), ← Finset.mul_sum, z, mul_zero])
    have jV' : j ∉ ids (act (V.ask k s')) := by
      show j ∉ insert k _; rw [Finset.mem_insert, not_or]; exact ⟨kj, hjV⟩
    have p2' : Proper ((V.ask k s').ask j d) := ⟨(oV.asked s').1, jV'⟩
    have sd' : SameDrawing (act (X'.ask k s')) (act ((V.ask k s').ask j d)) := by
      refine draws_same ?_ ?_
      · show insert k (ids (act X')) = insert j (insert k (ids (act V)))
        rw [dX'.names, kV.done.names]; exact Finset.insert_comm _ _ _
      · show (draw (act X')).map _ = ((draw (act V)).map _).map _
        rw [eX']; show ((draw (act V)).map _).map _ = _
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun v _ => ?_
        by_cases h1 : v.strip = d
        · have h2 : ¬ v.strip = s' := fun x => sd (x.symm.trans h1)
          have h3 : ¬ d = s' := fun x => sd x.symm
          simp [askWay, h1, h3]
        · by_cases h2 : v.strip = s'
          · have h3 : ¬ s' = d := sd
            simp [askWay, h2, h3]
          · simp [askWay, h1, h2]
    refine (same.and (z'.and (sure_before (.ask j d .now) p2' (oV.asked s').2))).mono fun O W a => ?_
    obtain ⟨a1, a2, a3⟩ := a
    refine a1.trans (le_antisymm ?_ (hit_nonneg _ _ _ _ _))
    rw [← a2]
    show pageShare O (X'.ask k s') _ ≤ pageShare O (V.ask k s') _
    rw [pageShare_same sd', ← a3 fun Z => Z = insert k Y]
    refine pageShare_mono fun x _ e => ?_
    rw [e]; refine Finset.inter_eq_left.2 (Finset.insert_subset_insert _ ?_)
    rw [kV.done.names]; exact Yb

/-- **A row that consists of one strip,** for a page that has no way there. -/
theorem at_c_alone {b : Course n} (o : Ok b k Y) (no : ¬ There (draw (act b)) Y c) {μ : ℕ} (μ0 : 0 < μ) {x : G} {X : Course m} {s : Fin m} (h : Shows b μ (unit x c) X s) :
    Sure fun O => val O b k Y μ (unit x c) = 0 := by
  have sz : norm2 x ≤ (μ * μ : ℕ) := by
    have := shows_size μ0 h
    rwa [show size (unit x c) = norm2 x by
      rw [size, Finset.sum_eq_single c (fun a _ ha => by simp [unit, ha, norm2]) (by simp)]; simp [unit]] at this
  obtain ⟨A, hA⟩ : ∃ A : ℕ, norm2 x = A := ⟨(norm2 x).toNat, (Int.toNat_of_nonneg (norm2_nonneg x)).symm⟩
  rw [hA] at sz
  have le : A ≤ μ * μ := by exact_mod_cast sz
  let ρ : G → Option (Fin n) → Fin n → G := fun x i => i.elim (unit x c) (unit 1)
  let w : ℕ → Option (Fin n) → ℕ := fun B i => i.elim 1 fun s => if s = c then μ * μ - B else μ * μ
  have frame : ∀ (y : G) (B : ℕ), norm2 y = B → B ≤ μ * μ → ∑ i, (w B i : G) • outer (ρ y i) = ((μ * μ : ℕ) : G) • 1 := fun y B hB hle => by
    rw [Fintype.sum_option]
    have e : ∀ s, (w B (some s) : G) • outer (ρ y (some s)) = ((μ : G) * μ + if s = c then -(B : G) else 0) • outer (unit 1 s) := fun s => by
      by_cases q : s = c
      · simp only [w, ρ, Option.elim_some, if_pos q]; rw [Nat.cast_sub hle]; push_cast; ring_nf
      · simp [w, ρ, q]
    rw [Finset.sum_congr rfl fun s _ => e s, sum_unit, diagonal_two]
    show ((1 : ℕ) : G) • outer (unit y c) + _ = _
    rw [outer_unit, hB, show norm2 (1 : G) = 1 by simp [norm2]]; push_cast; module
  have f1 := (val_frame o μ0 (ρ x) (w A) (frame x A hA le)).2
  have f2 := (val_frame o μ0 (ρ (μ : G)) (w (μ * μ)) (frame _ _ (norm2_nat μ) le_rfl)).2
  refine ((f1.and f2).and (val_is o μ0 (shows_itself b c μ0))).mono fun O W a => ?_
  obtain ⟨⟨a1, a2⟩, a3⟩ := a
  rw [Fintype.sum_option] at a1 a2
  have z : val O b k Y μ (ρ (μ : G) none) = 0 := a3.symm.trans (hit_absent W o no)
  rw [z, mul_zero, zero_add] at a2
  have le2 : ∑ s, (w (μ * μ) (some s) : ℝ) * val O b k Y μ (ρ (μ : G) (some s)) ≤ ∑ s, (w A (some s) : ℝ) * val O b k Y μ (ρ x (some s)) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (by
      simp only [w, Option.elim_some]; split_ifs
      · simp
      · exact le_rfl) (val_nonneg _ _ _ _ _ _)
  have n1 : (w A none : ℝ) = 1 := by simp [w]
  rw [n1, one_mul] at a1
  have := val_nonneg O b k Y μ (ρ x none)
  exact le_antisymm (by show val O b k Y μ (ρ x none) ≤ 0; linarith) (val_nonneg _ _ _ _ _ _)

/-- **A sum of two rows,** of which one consists of the strip `c` alone. If each has the relative frequency zero for
the page, in every multiple and every normalization that occurs, then so does the sum. -/
theorem put_together (o : Ok b k Y) {μ : ℕ} (μ0 : 0 < μ) {x : G} (x0 : x ≠ 0) {r r2 : Fin n → G} (r20 : r2 ≠ fun _ => 0) (sum : ∀ a, r a = unit x c a + r2 a) (r0 : r ≠ fun _ => 0)
    {X : Course m} {s : Fin m} (h : Shows b μ r X s)
    (z1 : ∀ (M : ℕ) (y : G), 0 < M → (∃ (m' : ℕ) (V : Course m') (s' : Fin m'), Shows b M (unit y c) V s') → Sure fun O => val O b k Y M (unit y c) = 0)
    (z2 : ∀ (M : ℕ) (y : G), 0 < M → y ≠ 0 → (∃ (m' : ℕ) (V : Course m') (s' : Fin m'), Shows b M (fun a => y * r2 a) V s') → Sure fun O => val O b k Y M (fun a => y * r2 a) = 0) :
    Sure fun O => hit O X k s Y = 0 := by
  have p1 := norm2_pos x0
  have p2 := size_pos' r20
  obtain ⟨A1, hA1⟩ : ∃ A : ℕ, norm2 x = A := ⟨(norm2 x).toNat, (Int.toNat_of_nonneg p1.le).symm⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℕ, size r2 = A := ⟨(size r2).toNat, (Int.toNat_of_nonneg p2.le).symm⟩
  rw [hA1] at p1; rw [hA2] at p2
  have A10 : 0 < A1 := by exact_mod_cast p1
  have A20 : 0 < A2 := by exact_mod_cast p2
  have cA : ((size r2 : ℤ) : G) = A2 := by rw [hA2]; simp
  let B : ℕ := (A1 + A2) * A1 * A2
  have B0 : 0 < B := Nat.mul_pos (Nat.mul_pos (by omega) A10) A20
  let t : ℕ := 2 * B
  have t0 : 0 < t := by omega
  let J : ℕ := t * μ
  have J0 : 0 < J := Nat.mul_pos t0 μ0
  have big : 2 * B ≤ J * J := by
    have h1 : t ≤ J := Nat.le_mul_of_pos_right _ μ0
    have h2 : 1 ≤ J := J0
    calc 2 * B = t * 1 := by simp [t]
      _ ≤ J * J := Nat.mul_le_mul h1 h2
  let M : ℕ := A2 * J
  have M0 : 0 < M := Nat.mul_pos A20 J0
  let q : Fin n → G := fun a => (A2 : G) * (A2 * unit x c a - A1 * r2 a)
  let w : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => B) fun s => J * J - (if s = c then 2 * B else B)
  let ρ : Fin n ⊕ Fin n → Fin n → G := Sum.elim (over r2) (unit (A2 : G))
  have rest : ∑ i, (w i : G) • outer (ρ i) = ((M * M : ℕ) : G) • (1 : Matrix (Fin n) (Fin n) G) - ((B : G) * A2) • outer r2 - ((B : G) * (A2 * A2)) • outer (unit 1 c) := by
    rw [Fintype.sum_sum_type]
    have e : ∀ s, (w (.inr s) : G) • outer (ρ (.inr s)) = (((J : G) * J - B) + if s = c then -(B : G) else 0) • outer (unit (A2 : G) s) := fun s => by
      by_cases h : s = c
      · simp only [w, ρ, Sum.elim_inr, if_pos h]; rw [Nat.cast_sub big]; push_cast; ring_nf
      · simp only [w, ρ, Sum.elim_inr, if_neg h]; rw [Nat.cast_sub (by omega)]; push_cast; ring_nf
    rw [Finset.sum_congr rfl fun s _ => e s, sum_unit, diagonal_two, norm2_nat]
    simp only [w, ρ, Sum.elim_inl]
    rw [← Finset.smul_sum, sum_over, cA]
    simp only [M]; push_cast; module
  have ou : outer (unit x c) = (A1 : G) • outer (unit 1 c) := by rw [outer_unit, hA1]; simp
  have mix : ((A1 * A2 : ℕ) : G) • outer (fun a => (A2 : G) * r a) + outer q =
      (((A1 + A2) * A2 : ℕ) : G) • outer (unit ((A2 : G) * x) c) + (((A1 + A2) * A1 : ℕ) : G) • outer (fun a => (A2 : G) * r2 a) := by
    have e : unit ((A2 : G) * x) c = fun a => (A2 : G) * unit x c a := by funext a; simp [unit]
    rw [e]
    ext1 a a'
    simp only [Matrix.add_apply, Matrix.smul_apply, outer, smul_eq_mul, q, sum, star_mul', star_sub, star_add, star_natCast]
    push_cast; ring
  let ρ1 : Option (Option (Fin n ⊕ Fin n)) → Fin n → G := fun i => i.elim (fun a => (A2 : G) * r a) fun i => i.elim q ρ
  let w1 : Option (Option (Fin n ⊕ Fin n)) → ℕ := fun i => i.elim (A1 * A2) fun i => i.elim 1 w
  let ρ2 : Option (Option (Fin n ⊕ Fin n)) → Fin n → G := fun i => i.elim (unit ((A2 : G) * x) c) fun i => i.elim (fun a => (A2 : G) * r2 a) ρ
  let w2 : Option (Option (Fin n ⊕ Fin n)) → ℕ := fun i => i.elim ((A1 + A2) * A2) fun i => i.elim ((A1 + A2) * A1) w
  have whole : (((A1 + A2) * A2 : ℕ) : G) • outer (unit ((A2 : G) * x) c) + (((A1 + A2) * A1 : ℕ) : G) • outer (fun a => (A2 : G) * r2 a) + ∑ i, (w i : G) • outer (ρ i) = ((M * M : ℕ) : G) • 1 := by
    have e : outer (unit ((A2 : G) * x) c) = ((A2 : G) * A2 * A1) • outer (unit 1 c) := by
      rw [outer_unit, norm2_mul, norm2_nat, hA1]; push_cast; rfl
    rw [rest, outer_smul, norm2_nat, e]
    simp only [B]; push_cast; module
  have f1 := val_frame o M0 ρ1 w1 (by
    rw [Fintype.sum_option, Fintype.sum_option, ← whole, ← mix, ← add_assoc]
    show ((A1 * A2 : ℕ) : G) • outer (fun a => (A2 : G) * r a) + ((1 : ℕ) : G) • outer q + _ = _
    rw [Nat.cast_one, one_smul]; rfl)
  have f2 := val_frame o M0 ρ2 w2 (by rw [Fintype.sum_option, Fintype.sum_option, ← whole, ← add_assoc]; rfl)
  have a20 : (A2 : G) ≠ 0 := by exact_mod_cast A20.ne'
  have e1 := z1 M ((A2 : G) * x) M0 (f2.1 none (Nat.mul_pos (by omega) A20).ne')
  have e2 := z2 M (A2 : G) M0 a20 (f2.1 (some none) (Nat.mul_pos (by omega) A10).ne')
  obtain ⟨⟨m', V, s', hV⟩, sc⟩ := val_scale o μ0 t0 r0 h
  have hV' : Shows b M (fun a => (A2 : G) * r a) V s' := shows_times hV A20
  refine (((f1.2.and f2.2).and (e1.and e2)).and (((val_is o μ0 h).and sc).and ((val_is o J0 hV).and (val_is o M0 hV')))).mono fun O _ a => ?_
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := a
  rw [Fintype.sum_option, Fintype.sum_option] at a1 a2
  have g1 : val O b k Y M (ρ2 none) = 0 := a3
  have g2 : val O b k Y M (ρ2 (some none)) = 0 := a4
  rw [g1, g2, mul_zero, mul_zero, zero_add, zero_add] at a2
  have same : ∑ i, (w1 (some (some i)) : ℝ) * val O b k Y M (ρ1 (some (some i))) = ∑ i, (w2 (some (some i)) : ℝ) * val O b k Y M (ρ2 (some (some i))) := rfl
  rw [same, a2] at a1
  have n1 : 0 ≤ (w1 (some none) : ℝ) * val O b k Y M (ρ1 (some none)) := mul_nonneg (Nat.cast_nonneg _) (val_nonneg _ _ _ _ _ _)
  have n2 : 0 ≤ (w1 none : ℝ) * val O b k Y M (ρ1 none) := mul_nonneg (Nat.cast_nonneg _) (val_nonneg _ _ _ _ _ _)
  have n3 : (w1 none : ℝ) * val O b k Y M (ρ1 none) = 0 := by linarith
  have n4 : (w1 none : ℝ) ≠ 0 := by show ((A1 * A2 : ℕ) : ℝ) ≠ 0; exact_mod_cast (Nat.mul_pos A10 A20).ne'
  have n5 : val O b k Y M (fun a => (A2 : G) * r a) = 0 := (mul_eq_zero.1 n3).resolve_left n4
  rw [a5, a6, show val O b k Y (t * μ) r = hit O V k s' Y from a7.symm, a8, n5, mul_zero]
end

/-! ## Operations as matrices of Gaussian integers -/

theorem table_of (S : CoherentSum n) : ∃ Q : Matrix (Fin n) (Fin n) G, ∀ a c, S.matrix a c = num (Q a c) := by
  induction S with
  | nil => exact ⟨0, fun a c => by simp [CoherentSum.matrix, num_zero]⟩
  | cons u S ih =>
    obtain ⟨Q, h⟩ := ih
    obtain ⟨P, hP⟩ := Eighth.doing_of u
    refine ⟨fun a c => (if c = P.src a then (⟨0, 1⟩ : G) ^ P.steps a else 0) + Q a c, fun a c => ?_⟩
    have e : CoherentSum.matrix (u :: S) = Paper50.matrix u + CoherentSum.matrix S := by simp [CoherentSum.matrix]
    rw [e, Matrix.add_apply, h, hP.2, num_add]
    congr 1
    split_ifs
    · rw [num_steps]
    · rw [num_zero]

end Paper50.InMarks

open Paper50.InMarks in
#print axioms put_together
