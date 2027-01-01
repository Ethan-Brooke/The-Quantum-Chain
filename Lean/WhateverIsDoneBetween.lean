/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import APartOfAStrip

/-!
# A page does not occur where its amplitude is zero

**Theorem** (`never`, `not_once`). Let the ways of a page cancel at a strip, in any proper course with a nonzero total,
with any number of questions and any lossless operations between them. Then there is a finite list of courses such that an
occupant of the foundation that performs them again and again never has this page together with the answer yes at that
strip.

The proof is by induction on the course. `CombinationsOfRows.lean` treats a question. An operation whose multiplier `N` is
the squared modulus of a Gaussian integer is treated by composing rows. For other multipliers, such as 3, a row that is
normalized by the square root of `N` cannot be compared with the rows that were used before. In this case each strip is
divided with the multiplier `N`, and `a_part` is applied (`any_whole`).
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Minimal.Stages.Own (Doing sums num G num_mul num_add num_zero num_sum num_nat num_star num_steps)
open Classical

variable {n m : ℕ}

theorem Tells.trans {b : Course n} {X : Course m} {j : ℕ} {V : Course j} {Q : Matrix (Fin m) (Fin n) G} {P : Matrix (Fin j) (Fin m) G} (t : Tells b X Q) (t' : Tells X V P) : Tells b V (P * Q) := fun Z s => by
  rw [t' Z s]; simp only [t Z, Matrix.mul_apply, num_sum, num_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

theorem whole_trans {j : ℕ} {Q : Matrix (Fin m) (Fin n) G} {P : Matrix (Fin j) (Fin m) G} {N B : ℕ} (q : Qᴴ * Q = (B : G) • 1) (p : Pᴴ * P = (N : G) • 1) :
    (P * Q)ᴴ * (P * Q) = ((N * B : ℕ) : G) • 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, p, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, q, smul_smul, Nat.cast_mul]

/-- Further strips that carry no way can be added up to a given number. -/
theorem with_room (X : Course m) (T : ℕ) (h : m ≤ T) : ∃ V : Course T, Done X V ∧ (∀ Z (i : Fin m), tally (draw (act V)) Z (Fin.castLE h i) = tally (draw (act X)) Z i) ∧
    (∀ Z (i : Fin m), There (draw (act V)) Z (Fin.castLE h i) ↔ There (draw (act X)) Z i) ∧ ∀ Z (t : Fin T), m ≤ t.val → ¬ There (draw (act V)) Z t := by
  induction T, h using Nat.le_induction with
  | base => exact ⟨X, .now, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ t ht => absurd t.isLt (by omega)⟩
  | succ T h ih =>
    obtain ⟨V, d, t1, t2, t3⟩ := ih
    have e : ∀ i : Fin m, Fin.castLE (Nat.le_succ_of_le h) i = (Fin.last T).succAbove (Fin.castLE h i) := fun i => by
      rw [Fin.succAbove_last]; rfl
    have th : ∀ Z j, There (draw (act (V.room (Fin.last T)))) Z ((Fin.last T).succAbove j) ↔ There (draw (act V)) Z j := fun Z j => by
      constructor
      · rintro ⟨w, hw, e1, e2⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show w ∈ (draw (act V)).map (roomWay (Fin.last T)) from hw)
        exact ⟨u, hu, e1, Fin.succAbove_right_injective e2⟩
      · rintro ⟨u, hu, e1, e2⟩
        exact ⟨roomWay (Fin.last T) u, List.mem_map_of_mem hu, e1, by rw [← e2]; rfl⟩
    refine ⟨V.room (Fin.last T), d.room _, fun Z i => ?_, fun Z i => ?_, fun Z t => ?_⟩
    · rw [e]; exact ((tally_room (draw (act V)) (Fin.last T) Z).2 _).trans (t1 Z i)
    · rw [e, th]; exact t2 Z i
    · refine Fin.lastCases (fun _ => ?_) (fun j hj => ?_) t
      · rintro ⟨w, hw, -, e2⟩
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 (show w ∈ (draw (act V)).map (roomWay (Fin.last T)) from hw)
        exact Fin.succAbove_ne _ _ e2
      · rw [← Fin.succAbove_last, th]; exact t3 Z j hj

/-- A positive integer is a sum of four squares, of which the first two are not both zero. -/
theorem four_squares {N : ℕ} (N0 : 0 < N) : ∃ a b c d : ℕ, a * a + b * b + c * c + d * d = N ∧ (⟨(a : ℤ), (b : ℤ)⟩ : G) ≠ 0 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares N
  by_cases q : a = 0 ∧ b = 0
  · refine ⟨c, d, a, b, by rw [← h]; ring, fun e => ?_⟩
    have h1 := congrArg Zsqrtd.re e; have h2 := congrArg Zsqrtd.im e
    simp at h1 h2
    rw [q.1, q.2, h1, h2] at h; simp at h; omega
  · refine ⟨a, b, c, d, by rw [← h]; ring, fun e => q ?_⟩
    have h1 := congrArg Zsqrtd.re e; have h2 := congrArg Zsqrtd.im e
    simp at h1 h2
    exact ⟨h1, h2⟩

section
variable {b : Course n} {k : ℕ} {Y : Finset ℕ}

/-- **From rows normalized by an integer to operations with any multiplier.** -/
theorem any_whole (clean : ∀ {k : ℕ} {Y : Finset ℕ}, Ok b k Y → ∀ {m : ℕ} {μ : ℕ} {r : Fin n → G} {X : Course m} {s : Fin m}, 0 < μ → Shows b μ r X s →
      ∑ a, num (r a) * tally (draw (act b)) Y a = 0 → Sure fun O => hit O X k s Y = 0)
    (o : Ok b k Y) {X : Course m} (d : Done b X) {P : Matrix (Fin m) (Fin n) G} (t : Tells b X P) {N : ℕ} (N0 : 0 < N) (e : Pᴴ * P = (N : G) • 1)
    (s : Fin m) (gone : tally (draw (act X)) Y s = 0) : Sure fun O => hit O X k s Y = 0 := by
  by_cases r0 : P s = fun _ => 0
  · refine hit_zero (d.ok o) fun Z => ?_
    rw [t Z s, r0]; simp [num_zero]
  obtain ⟨a1, a2, a3, a4, sq, α0⟩ := four_squares N0
  set α : G := ⟨(a1 : ℤ), (a2 : ℤ)⟩ with hα
  have sα : star α ≠ 0 := fun h => α0 (by rw [← star_star α, h, star_zero])
  have nα := norm2_pos α0
  have nsα : norm2 (star α) = norm2 α := by simp [norm2]
  let ρ : Fin n → G := fun i => star α * P s i
  have ρ0 : ρ ≠ fun _ => 0 := fun h => r0 (funext fun i => (mul_eq_zero.1 (congrFun h i)).resolve_left sα)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, size (P s) = A := ⟨(size (P s)).toNat, (Int.toNat_of_nonneg (size_nonneg _)).symm⟩
  have A0 : 0 < A := by have := size_pos' r0; rw [hA] at this; exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, size ρ = M := ⟨(size ρ).toNat, (Int.toNat_of_nonneg (size_nonneg _)).symm⟩
  have M0 : 0 < M := by have := size_pos' ρ0; rw [hM] at this; exact_mod_cast this
  have MA : (M : ℤ) = norm2 α * A := by rw [← hM, ← hA, ← nsα]; exact size_times _ _
  -- the row, multiplied by the conjugate of `α`, with a normalization that is an integer
  obtain ⟨m', V, sV, hV⟩ := (val_frame o M0 (fun i : Option (Fin n) => i.elim ρ (over ρ)) (fun i => i.elim M fun _ => 1) (by
    rw [Fintype.sum_option]
    show (M : G) • outer ρ + ∑ i, ((1 : ℕ) : G) • outer (over ρ i) = _
    rw [Finset.sum_congr rfl fun i _ => (by rw [Nat.cast_one, one_smul] : ((1 : ℕ) : G) • outer (over ρ i) = outer (over ρ i)), sum_over, hM]
    push_cast; module)).1 none M0.ne'
  obtain ⟨dV, PV, x, y, NV, x0, y0, tV, eV, fV, qV⟩ := hV
  have qV : ∀ a, y * PV sV a = x * (star α * P s a) := qV
  let V2 := V.ways (ops (mixF Finset.univ))
  have dV2 : Done b V2 := dV.ways _ (ops_ne (mixF_ne _)) (mixF_free _)
  obtain ⟨p, dp, tp, hp, np⟩ := with_room V2 (m' + m') (Nat.le_add_right _ _)
  have left : ∀ i, Fin.castLE (Nat.le_add_right m' m') i = Fin.castAdd m' i := fun _ => rfl
  have blank : ∀ Z i, ¬ There (draw (act p)) Z (Fin.natAdd m' i) := fun Z i => np Z _ (Nat.le_add_right _ _)
  have tp1 : ∀ Z i, tally (draw (act p)) Z (Fin.castAdd m' i) = tally (draw (act V)) Z i := fun Z i => (tp Z i).trans (tally_mix _ _ _)
  have tp2 : ∀ Z i, tally (draw (act p)) Z (Fin.natAdd m' i) = 0 := fun Z i => absent_left (blank Z i)
  have full : ∀ Z u, There (draw (act p)) Z u → There (draw (act p)) Z (Fin.castAdd m' sV) := fun Z u => by
    refine Fin.addCases (fun i h => ?_) (fun i h => absurd h (blank Z i)) u
    have h := (hp Z i).1 h
    refine (hp Z sV).2 ((there_mix _ _ _).2 (.inr ⟨Finset.mem_univ _, ?_⟩))
    rcases (there_mix _ _ _).1 h with h | ⟨-, t, _, h⟩
    · exact ⟨i, Finset.mem_univ _, h⟩
    · exact ⟨t, Finset.mem_univ _, h⟩
  have Dp : Done b p := dV2.trans dp
  let Pp : Matrix (Fin (m' + m')) (Fin n) G := Fin.addCases (fun i => PV i) fun _ _ => 0
  have PL : ∀ i c, Pp (Fin.castAdd m' i) c = PV i c := fun i c => by simp only [Pp, Fin.addCases_left]
  have PR : ∀ i c, Pp (Fin.natAdd m' i) c = 0 := fun i c => by simp only [Pp, Fin.addCases_right]
  have sp : Shows b M ρ p (Fin.castAdd m' sV) := by
    refine ⟨Dp, Pp, x, y, NV, x0, y0, fun Z u => ?_, ?_, fV, fun a => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) u
      · rw [tp1, tV]; simp only [PL]
      · rw [tp2]; simp only [PR, num_zero, zero_mul, Finset.sum_const_zero]
    · rw [← eV]; ext1 a a'
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
      simp only [Matrix.conjTranspose_apply, PL, PR, mul_zero, Finset.sum_const_zero, add_zero]
    · rw [PL]; exact qV a
  have z : ∑ a, num (ρ a) * tally (draw (act b)) Y a = 0 := by
    have : ∑ a, num (ρ a) * tally (draw (act b)) Y a = num (star α) * tally (draw (act X)) Y s := by
      rw [t Y s, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [num_mul, mul_assoc]
    rw [this, gone, mul_zero]
  have part := a_part (a := a1) (b := a2) (c := a3) (d := a4) (Dp.ok o) blank sV full (clean o M0 sp z) (by rw [sq]; exact N0)
  -- the row of the part of the strip
  let F := divide m' a1 a2 a3 a4
  have Fne : F ≠ [] := divide_ne
  have DF : Done b (p.ways (ops F)) := Dp.ways _ (ops_ne Fne) (free_of_same (N := N) N0 fun z => by rw [divide_back, sq])
  let β : G := ⟨-(a3 : ℤ), (a4 : ℤ)⟩
  let P4 : Matrix (Fin (m' + m')) (Fin n) G := Fin.addCases (fun i c => α * PV i c) fun i c => β * PV i c
  have PL4 : ∀ i c, P4 (Fin.castAdd m' i) c = α * PV i c := fun i c => by simp only [P4, Fin.addCases_left]
  have PR4 : ∀ i c, P4 (Fin.natAdd m' i) c = β * PV i c := fun i c => by simp only [P4, Fin.addCases_right]
  have nα' : num α = (a1 : ℂ) + a2 * I := by simp [num, hα]
  have nβ' : num β = -(a3 : ℂ) + a4 * I := by simp [num, β]
  have t4 : Tells b (p.ways (ops F)) P4 := fun Z u => by
    refine (congrFun (tally_ops Fne (act p) Z) u).trans ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · rw [divide_left, tp1, tp2, tV, mul_zero, add_zero, ← nα', Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [PL4, num_mul]; ring
    · rw [divide_right, tp1, tp2, tV, mul_zero, zero_add, ← nβ', Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [PR4, num_mul]; ring
  have e4 : P4ᴴ * P4 = ((N * NV : ℕ) : G) • 1 := by
    have two : star α * α + star β * β = (N : G) := by
      have h : norm2 α + norm2 β = N := by
        rw [← sq]; show (a1 : ℤ) * a1 + a2 * a2 + (-(a3 : ℤ) * -(a3 : ℤ) + a4 * a4) = _; push_cast; ring
      rw [star_mul_sq, star_mul_sq, ← Int.cast_add, h, Int.cast_natCast]
    have : P4ᴴ * P4 = (N : G) • (PVᴴ * PV) := by
      ext1 a a'
      rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.conjTranspose_apply, PL4, PR4, star_mul']
      rw [← two]; ring
    rw [this, eV, smul_smul, Nat.cast_mul]
  -- the strip `s` of `X` with a larger normalization, so that the two can be compared
  have oX := d.ok o
  have u0 : unit ((1 : ℕ) : G) s ≠ fun _ => 0 := fun h => by simpa [unit] using congrFun h s
  have h1 := shows_itself X s one_pos
  obtain ⟨⟨m2, X2, s2, h2⟩, sc⟩ := val_scale oX one_pos A0 u0 h1
  have i2 := val_is oX (Nat.mul_pos A0 one_pos) h2
  obtain ⟨d2, P2, x2, y2, N2, x20, y20, t2, e2, f2, q2⟩ := h2
  have pos : 0 < norm2 x2 * norm2 x * (norm2 α * norm2 α) * (A * A) * N :=
    mul_pos (mul_pos (mul_pos (mul_pos (norm2_pos x20) (norm2_pos x0)) (mul_pos nα nα)) (by exact_mod_cast Nat.mul_pos A0 A0)) (by exact_mod_cast N0)
  obtain ⟨W, hW⟩ : ∃ W : ℕ, norm2 x2 * norm2 x * (norm2 α * norm2 α) * (A * A) * N = W := ⟨_, (Int.toNat_of_nonneg pos.le).symm⟩
  have W0 : 0 < W := by rw [hW] at pos; exact_mod_cast pos
  have same := same_row_exact o (d.trans d2) DF (t.trans t2) t4 (x := y2 * x * (star α * α)) (x' := y * x2) (M := W)
    (mul_ne_zero (mul_ne_zero y20 x0) (mul_ne_zero sα α0)) (mul_ne_zero y0 x20) W0
    (by
      rw [whole_trans e e2, smul_smul, star_mul_sq, ← Int.cast_natCast (R := G) W, ← hW, ← Int.cast_natCast (R := G) (N2 * N), ← Int.cast_mul]; congr 2
      rw [norm2_mul, norm2_mul, norm2_mul, nsα]; push_cast at f2 ⊢
      linear_combination norm2 x * norm2 α * norm2 α * N * f2)
    (by
      rw [e4, smul_smul, star_mul_sq, ← Int.cast_natCast (R := G) W, ← hW, ← Int.cast_natCast (R := G) (N * NV), ← Int.cast_mul]; congr 2
      rw [norm2_mul]; push_cast
      rw [MA] at fV
      linear_combination norm2 x2 * N * fV)
    (s := s2) (s' := Fin.castAdd m' sV) (fun a => by
      have h3 : y2 * (P2 * P) s2 a = x2 * P s a := by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_eq_single s (fun c _ hc => by rw [← mul_assoc, q2, unit, if_neg hc]; ring) (by simp), ← mul_assoc, q2, unit, if_pos rfl]; push_cast; ring
      have h4 : y * P4 (Fin.castAdd m' sV) a = α * x * (star α * P s a) := by
        rw [PL4]; linear_combination α * qV a
      linear_combination x * (star α * α) * h3 - x2 * h4)
  refine ((val_is oX one_pos h1).and (sc.and (i2.and (same.and part)))).mono fun O _ h => ?_
  obtain ⟨j1, j2, j3, j4, j5⟩ := h
  rw [j1, j2, ← j3, j4, j5, mul_zero]
end

/-! ## Every course -/

/-- **A page does not occur where its amplitude is zero.** This is stated for every course and for every continuation
of it. -/
theorem never : ∀ {n : ℕ} (b : Course n), ∀ {k : ℕ} {Y : Finset ℕ}, Ok b k Y → ∀ {m : ℕ} {μ : ℕ} {r : Fin n → G} {X : Course m} {s : Fin m}, 0 < μ → Shows b μ r X s →
    ∑ a, num (r a) * tally (draw (act b)) Y a = 0 → Sure fun O => hit O X k s Y = 0 := by
  have none_asked : ∀ {n : ℕ} (b : Course n), ids (act b) = ∅ → ∀ {k : ℕ} {Y : Finset ℕ}, Ok b k Y → ∀ {m : ℕ} {μ : ℕ} {r : Fin n → G} {X : Course m} {s : Fin m}, Shows b μ r X s →
      ∑ a, num (r a) * tally (draw (act b)) Y a = 0 → Sure fun O => hit O X k s Y = 0 := by
    intro n b i k Y o m μ r X s h z
    refine hit_zero (h.1.ok o) fun Z => ?_
    have Y0 : Y = ∅ := Finset.subset_empty.1 (i ▸ o.page)
    by_cases q : Z = ∅
    · rw [q, ← Y0]; exact shows_left h z
    · exact tally_off (fun hz => q (Finset.subset_empty.1 (by rw [h.1.names, i] at hz; exact hz))) s
  intro n b
  induction b with
  | run M => intro k Y o m μ r X s μ0 h z; exact none_asked _ rfl o h z
  | @ways n p S ih =>
    intro k Y o m μ r X s μ0 h z
    have op : Ok p k Y := by
      have i := ids_ways p o.proper.2.1
      exact ⟨o.proper.1, (left_ways o.proper).1 o.left, by rw [← i]; exact o.new, by rw [← i]; exact o.page⟩
    obtain ⟨B, B0, e⟩ := o.proper.2.2
    obtain ⟨Q, hQ⟩ := table_of S
    have QQ : Qᴴ * Q = (B : G) • (1 : Matrix (Fin n) (Fin n) G) := by
      ext1 a a'
      apply num_inj
      have := congrFun (congrFun e a) a'
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this ⊢
      simp only [Matrix.conjTranspose_apply, hQ] at this
      rw [num_sum]; simp only [Matrix.conjTranspose_apply, num_mul, Minimal.Stages.Own.num_star]
      rw [this]; split_ifs <;> simp [num]
    have left : Tells p (p.ways S) Q := fun Z a => by
      show tally (draw (several (act p) S)) Z a = _
      rw [tally_several S o.proper.2.1, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun c _ => by rw [hQ]
    have gone := shows_left h z
    obtain ⟨d, P, u, y, N, u0, y0, t, e1, f, q⟩ := h
    have N0 : 0 < N := by
      by_contra no
      have : N = 0 := by omega
      rw [this] at f; push_cast at f
      have := norm2_pos u0
      have : (0 : ℤ) < μ := by exact_mod_cast μ0
      have := mul_pos (norm2_pos u0) (mul_pos this this)
      linarith
    exact any_whole ih op ((Done.now.ways S o.proper.2.1 o.proper.2.2).trans d) (left.trans t) (Nat.mul_pos N0 B0) (whole_trans QQ e1) s gone
  | @room n p v ih =>
    intro k Y o m μ r X s μ0 h z
    have op : Ok p k Y := ⟨o.proper, left_room.1 o.left, o.new, o.page⟩
    refine ih op μ0 (shows_room h) ?_
    rw [Fin.sum_univ_succAbove _ v] at z
    have a1 : tally (draw (act (p.room v))) Y v = 0 := (tally_room (draw (act p)) v Y).1
    have a2 : ∀ a, tally (draw (act (p.room v))) Y (v.succAbove a) = tally (draw (act p)) Y a := (tally_room (draw (act p)) v Y).2
    rw [a1, mul_zero, zero_add] at z
    rw [← z]; exact Finset.sum_congr rfl fun a _ => by rw [a2]
  | @ask n p j c ih =>
    intro k Y o m μ r X s μ0 h z
    have hj : j ∉ ids (act p) := o.proper.2
    have kp : k ∉ ids (act p) := fun x => o.new (Finset.mem_insert_of_mem x)
    have lp : Left p := (left_ask o.proper).1 o.left
    by_cases r0 : r = fun _ => 0
    · refine hit_zero (h.1.ok o) fun Z => shows_left h ?_
      rw [r0]; simp [num_zero]
    have zero' : ∀ {Y' : Finset ℕ}, Y' ⊆ ids (act p) → ∀ {m' : ℕ} (V : Course m') (s' : Fin m') (M : ℕ) (v : Fin n → G), 0 < M → Shows p M v V s' →
        ∑ a, num (v a) * tally (draw (act p)) Y' a = 0 → Sure fun O => hit O V k s' Y' = 0 := fun {_} hY {_} V s' M v M0 hs hz => ih ⟨o.proper.1, lp, kp, hY⟩ M0 hs hz
    by_cases q : j ∈ Y
    · -- the page contains the answer yes to the last question
      have Y0 : Y.erase j ⊆ ids (act p) := fun y hy => (Finset.mem_insert.1 (o.page (Finset.mem_of_mem_erase hy))).resolve_left (Finset.ne_of_mem_erase hy)
      have z' : num (r c) * tally (draw (act p)) (Y.erase j) c = 0 := by
        rw [Finset.sum_eq_single c (fun a _ ha => by rw [tally_asked p hj, if_pos q, if_neg ha, mul_zero]) (by simp), tally_asked p hj, if_pos q, if_pos rfl] at z
        exact z
      rcases mul_eq_zero.1 z' with e | e
      · have rc : r c = 0 := num_inj (e.trans num_zero.symm)
        refine kept_apart o hj μ0 r0 rc h (fun x => absurd q x) (Finset.sum_eq_zero fun a _ => ?_)
        rw [tally_off (fun h => hj (h q)), mul_zero]
      · have first := ih (k := j) (Y := Y.erase j) ⟨o.proper.1, lp, hj, Y0⟩ one_pos (shows_itself p c one_pos) (by
          rw [Finset.sum_eq_single c (fun a _ ha => by simp [unit, ha, num_zero]) (by simp), e, mul_zero])
        refine (first.and ((h.1.share o).and (hit_none (h.1.ok o) s))).mono fun O _ a => a.2.2 (a.2.1.trans ?_)
        have := a.1; unfold hit at this
        rw [Finset.insert_erase q] at this; exact this
    · -- the page does not contain it
      have Yp : Y ⊆ ids (act p) := fun y hy => (Finset.mem_insert.1 (o.page hy)).resolve_left fun e => q (e ▸ hy)
      have no : ¬ There (draw (act (p.ask j c))) Y c := by
        rintro ⟨v, hv, e1, e2⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show v ∈ (draw (act p)).map (askWay j c) from hv)
        by_cases us : u.strip = c
        · rw [askWay, if_pos us] at e1; exact q (e1 ▸ Finset.mem_insert_self _ _)
        · rw [askWay, if_neg us] at e2; exact us e2
      let r2 : Fin n → G := fun a => if a = c then 0 else r a
      have sum : ∀ a, r a = unit (r c) c a + r2 a := fun a => by by_cases h : a = c <;> simp [unit, r2, h]
      have z2 : ∑ a, num (r2 a) * tally (draw (act p)) Y a = 0 := by
        rw [← z]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [tally_asked p hj, if_neg q]
        by_cases h : a = c <;> simp [r2, h, num_zero]
      by_cases rc : r c = 0
      · refine kept_apart o hj μ0 r0 rc h (fun _ => zero' Yp) ?_
        rw [← z2]; exact Finset.sum_congr rfl fun a _ => by rw [sum a]; simp [unit, rc]
      by_cases r20 : r2 = fun _ => 0
      · have e : r = unit (r c) c := funext fun a => by rw [sum a, r20, add_zero]
        rw [e] at h
        exact ((val_is o μ0 h).and (at_c_alone o no μ0 h)).mono fun O _ a => a.1.trans a.2
      · refine put_together o μ0 rc r20 sum r0 h (fun M y M0 ⟨m', V, s', hV⟩ => at_c_alone o no M0 hV) fun M y M0 y0 ⟨m', V, s', hV⟩ => ?_
        have ne : (fun a => y * r2 a) ≠ fun _ => 0 := fun e => r20 (funext fun a => (mul_eq_zero.1 (congrFun e a)).resolve_left y0)
        refine ((val_is o M0 hV).and (kept_apart o hj M0 ne (by simp [r2]) hV (fun _ => zero' Yp) ?_)).mono fun O _ a => a.1.symm.trans a.2
        rw [Finset.sum_congr rfl fun a _ => (by rw [num_mul, mul_assoc] : num (y * r2 a) * tally (draw (act p)) Y a = num y * (num (r2 a) * tally (draw (act p)) Y a)), ← Finset.mul_sum, z2, mul_zero]

/-- **The same, for the course itself.** An occupant that performs a certain finite list again and again never has the
page `Y` together with the answer yes at a strip where the amplitude of `Y` is zero. -/
theorem not_once {n : ℕ} (b : Course n) {k : ℕ} {Y : Finset ℕ} (o : Ok b k Y) (c : Fin n) (gone : tally (draw (act b)) Y c = 0) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ q ∈ L, O.Again q.2) → O.Again (b.ask k c) ∧
      ∀ x, O.Does (b.ask k c) x → O.page x ≠ insert k Y := by
  refine ((sure_again (o.asked c).1 (o.asked c).2).and (never b o one_pos (shows_itself b c one_pos) ?_)).mono fun O W h => ⟨h.1, fun x d e => ?_⟩
  · rw [Finset.sum_eq_single c (fun a _ ha => by simp [unit, ha, num_zero]) (by simp), gone, mul_zero]
  · have := O.finite
    have h := h.2
    have some : Nonempty {x // O.Does (b.ask k c) x ∧ O.page x = insert k Y} := ⟨⟨x, d, e⟩⟩
    have all : Nonempty {x // O.Does (b.ask k c) x} := ⟨⟨x, d⟩⟩
    rw [hit, pageShare, div_eq_zero_iff] at h
    rcases h with h | h
    · exact (Nat.card_pos (α := {x // O.Does (b.ask k c) x ∧ O.page x = insert k Y})).ne' (by exact_mod_cast h)
    · exact (Nat.card_pos (α := {x // O.Does (b.ask k c) x})).ne' (by exact_mod_cast h)

end Paper50.InMarks

open Paper50.InMarks in
#print axioms never
open Paper50.InMarks in
#print axioms not_once
