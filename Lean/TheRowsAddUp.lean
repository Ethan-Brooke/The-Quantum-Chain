/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import TheSameRow

/-!
# The relative frequencies of the rows of a complete system add up

By `TheSameRow.lean` the relative frequency at a strip is a function of its normalized row. This function is `val`. It is
not negative. For rows that form a complete system, its values add up to the relative frequency of the earlier page
(`val_frame`). Every complete system of rows with Gaussian integer entries can be realized (`built`).
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Minimal.Stages.Own (Doing sums num G num_mul num_add num_zero num_sum num_nat)
open Classical

variable {n m : ℕ}

/-- The row with the entry `x` at the strip `c` and zero elsewhere. -/
def unit (x : G) (c : Fin n) : Fin n → G := fun a => if a = c then x else 0

theorem outer_zero : outer (fun _ : Fin n => (0 : G)) = 0 := by ext1 a b; simp [outer]
theorem outer_smul (x : G) (r : Fin n → G) : outer (fun a => x * r a) = ((norm2 x : ℤ) : G) • outer r := by
  ext1 a b; rw [Matrix.smul_apply, ← star_mul_sq]; simp only [outer, star_mul', smul_eq_mul]; ring

/-- **Every complete system of rows can be realized.** Each row `ρ i` occurs `w i` times, and the strip `c` is kept
apart. -/
theorem built (b : Course n) (c : Fin n) {M : ℕ} (M0 : 0 < M) {ι : Type} [Fintype ι] (ρ : ι → Fin n → G) (w : ι → ℕ)
    (h : outer (unit (M : G) c) + ∑ i, (w i : G) • outer (ρ i) = ((M * M : ℕ) : G) • 1) :
    ∃ (m' : ℕ) (V : Course m') (d : Fin m') (e : (Σ i, Fin (w i)) → Fin m'), Keeps b c V d ∧ Function.Injective e ∧ (∀ p, e p ≠ d) ∧
      (∃ (P : Matrix (Fin m') (Fin n) G) (L : G) (N : ℕ), L ≠ 0 ∧ Tells b V P ∧ Pᴴ * P = (N : G) • (1 : Matrix (Fin n) (Fin n) G) ∧ norm2 (1 : G) * N = norm2 L * (M * M) ∧
        (∀ p a, P (e p) a = L * ρ p.1 a) ∧ ∀ a, P d a = L * unit (M : G) c a) ∧ ∀ u, u ≠ d → (∀ p, e p ≠ u) → ∀ Z, tally (draw (act V)) Z u = 0 := by
  let J := Option (Σ i, Fin (w i))
  let T := n + Fintype.card J
  let g : J → Fin T := fun j => Fin.natAdd n (Fintype.equivFin J j)
  have gi : Function.Injective g := fun a b e => (Fintype.equivFin J).injective (Fin.natAdd_injective _ _ e)
  let c0 : Fin T := g none
  let rows : J → Fin n → G := fun j => j.elim (unit (M : G) c) fun p => ρ p.1
  let R' : Matrix (Fin T) (Fin n) G := Function.extend g rows fun _ _ => 0
  have R'g : ∀ j, R' (g j) = rows j := fun j => gi.extend_apply _ _ _
  have R'0 : ∀ i, (∀ j, g j ≠ i) → R' i = fun _ => 0 := fun i hi => Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; exact hi j e)
  have hR' : R'ᴴ * R' = ((M * M : ℕ) : G) • (1 : Matrix (Fin n) (Fin n) G) := by
    rw [table_outer, ← h, ← Fintype.sum_of_injective g gi (fun j => outer (rows j)) (fun i => outer (R' i))
      (fun i hi => by rw [R'0 i fun j e => hi ⟨j, e⟩]; exact outer_zero) fun j => by rw [R'g], Fintype.sum_option, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rows, Option.elim_some, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul G]
  have t1 : Tells b b (1 : Matrix (Fin n) (Fin n) G) := fun Z s => by
    rw [Finset.sum_eq_single s (fun a _ ha => by rw [Matrix.one_apply_ne (Ne.symm ha), num_zero, zero_mul]) (by simp), Matrix.one_apply_eq]
    simp [num]
  obtain ⟨V, R, kV, a1, a2, a3, a4⟩ := placed t1 c (T := T) (Nat.le_add_right _ _) c0
  obtain ⟨l, l0, turn⟩ := turn_elsewhere R' c0 (M * M) (Nat.mul_pos M0 M0) hR'
  obtain ⟨K, e1, e2, e3, e4⟩ := turn R (M : G) (by rw [a4, Matrix.conjTranspose_one, Matrix.one_mul]; congr 1; simp) fun a => by
    rw [R'g, a3]; show (M : G) * (1 : Matrix (Fin n) (Fin n) G) c a = if a = c then (M : G) else 0
    by_cases q : a = c
    · subst q; simp
    · rw [if_neg q, Matrix.one_apply_ne (Ne.symm q), mul_zero]
  obtain ⟨V1, k1, g2, g3⟩ := turned_there (N := M * M * (l * l)) (Nat.mul_pos (Nat.mul_pos M0 M0) (Nat.mul_pos l0 l0)) a1 a2 (by rw [e1]; congr 1; simp) e2 e3 e4
  let L : G := 2 * l
  have L0 : L ≠ 0 := by
    have : ((2 * l : ℕ) : G) ≠ 0 := by exact_mod_cast (by omega : 2 * l ≠ 0)
    simpa [L] using this
  let P : Matrix (Fin (T + T)) (Fin n) G := fun u => Fin.addCases (fun i a => if i = c0 then L * R' i a else 0) (fun i a => if i = c0 then 0 else L * R' i a) u
  have Pl : ∀ i, P (Fin.castAdd T i) = fun a => if i = c0 then L * R' i a else 0 := fun i => by simp only [P, Fin.addCases_left]
  have Pr : ∀ i, P (Fin.natAdd T i) = fun a => if i = c0 then 0 else L * R' i a := fun i => by simp only [P, Fin.addCases_right]
  have nL : num L = 2 * l := by
    rw [show L = ((2 * l : ℕ) : G) by simp [L], num_nat]; push_cast; rfl
  have nl : ∀ x : G, num (L * x) = 2 * num (l * x) := fun x => by rw [num_mul L x, num_mul (l : G) x, nL, num_nat]; ring
  have tP : Tells b V1 P := fun Z u => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · rw [g2, Pl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases q : i = c0
      · simp only [if_pos q]; rw [nl, q]; ring
      · simp only [if_neg q]; rw [num_zero]; ring
    · rw [g3, Pr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases q : i = c0
      · simp only [if_pos q]; rw [num_zero]; ring
      · simp only [if_neg q]; rw [nl]; ring
  have PP : Pᴴ * P = ((4 * (l * l) * (M * M) : ℕ) : G) • (1 : Matrix (Fin n) (Fin n) G) := by
    rw [table_outer, Fin.sum_univ_add, ← Finset.sum_add_distrib]
    have one : ∀ i, outer (P (Fin.castAdd T i)) + outer (P (Fin.natAdd T i)) = ((norm2 L : ℤ) : G) • outer (R' i) := fun i => by
      rw [Pl, Pr]
      by_cases q : i = c0
      · simp only [if_pos q]; rw [outer_smul, outer_zero, add_zero]
      · simp only [if_neg q]; rw [outer_smul, outer_zero, zero_add]
    rw [Finset.sum_congr rfl fun i _ => one i, ← Finset.smul_sum, ← table_outer, hR', smul_smul]
    congr 1
    rw [show norm2 L = ((2 * l : ℕ) : ℤ) * (2 * l : ℕ) by rw [← norm2_nat]; congr 1; simp [L]]
    push_cast; ring
  have sc : ∀ p, g (some p) ≠ c0 := fun p e => by simpa using gi e
  have far : ∀ i j : Fin T, Fin.natAdd T i ≠ Fin.castAdd T j := fun i j e => by
    have := congrArg Fin.val e; simp at this; omega
  refine ⟨T + T, V1, Fin.castAdd T c0, fun p => Fin.natAdd T (g (some p)), kV.trans k1, fun p q e => Option.some.inj (gi (Fin.natAdd_injective _ _ e)), fun p => far _ _,
    ⟨P, L, _, L0, tP, PP, ?_, fun p a => ?_, fun a => ?_⟩, fun u hu hp Z => ?_⟩
  · rw [show norm2 L = ((2 * l : ℕ) : ℤ) * (2 * l : ℕ) by rw [← norm2_nat]; congr 1; simp [L], show norm2 (1 : G) = 1 by simp [norm2]]
    push_cast; ring
  · rw [Pr]; simp only [if_neg (sc p), R'g]; rfl
  · rw [Pl]; simp only [if_true]; rw [R'g]; rfl
  · revert hu hp
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · intro hu _
      have : i ≠ c0 := fun e => hu (by rw [e])
      rw [g2]; simp [this, num_zero]
    · intro _ hp
      rw [g3]
      by_cases q : i = c0
      · simp [q, num_zero]
      · have : R' i = fun _ => 0 := R'0 i fun j e => by
          rcases j with _ | p
          · exact q e.symm
          · exact hp p (congrArg (Fin.natAdd T) e)
        simp [this, q, num_zero]

section
variable {b : Course n} {k : ℕ} {Y : Finset ℕ}

/-- The strip `c` itself. -/
theorem shows_itself (b : Course n) (c : Fin n) {M : ℕ} (M0 : 0 < M) : Shows b M (unit (M : G) c) b c := by
  have m0 : (M : G) ≠ 0 := by exact_mod_cast M0.ne'
  refine ⟨.now, 1, 1, M, 1, one_ne_zero, m0, fun Z s => ?_, by simp, by rw [norm2_nat]; simp [norm2], fun a => ?_⟩
  · rw [Finset.sum_eq_single s (fun a _ ha => by rw [Matrix.one_apply_ne (Ne.symm ha), num_zero, zero_mul]) (by simp), Matrix.one_apply_eq]
    simp [num]
  · by_cases q : a = c
    · subst q; simp [unit]
    · simp [unit, q, Matrix.one_apply_ne (Ne.symm q)]

/-- A row of a course with one further strip is a row of the course. -/
theorem shows_room {r : Fin (n + 1)} {μ : ℕ} {v : Fin (n + 1) → G} {X : Course m} {s : Fin m} (h : Shows (b.room r) μ v X s) : Shows b μ (fun a => v (r.succAbove a)) X s := by
  obtain ⟨d, P, x, y, N, x0, y0, t, e, f, q⟩ := h
  let P0 : Matrix (Fin m) (Fin n) G := fun i a => P i (r.succAbove a)
  refine ⟨(Done.now.room r).trans d, P0, x, y, N, x0, y0, fun Z u => ?_, ?_, f, fun a => q _⟩
  · rw [t, Fin.sum_univ_succAbove _ r]
    have a1 : tally (draw (act (b.room r))) Z r = 0 := (tally_room (draw (act b)) r Z).1
    have a2 : ∀ a, tally (draw (act (b.room r))) Z (r.succAbove a) = tally (draw (act b)) Z a := (tally_room (draw (act b)) r Z).2
    rw [a1, mul_zero, zero_add]; exact Finset.sum_congr rfl fun a _ => by rw [a2]
  · ext1 a a'
    have := congrFun (congrFun e (r.succAbove a)) (r.succAbove a')
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this ⊢
    simp only [Fin.succAbove_right_inj] at this
    exact this

/-- A row can be rescaled together with its normalization. -/
theorem shows_times {μ : ℕ} {r : Fin n → G} {X : Course m} {s : Fin m} (h : Shows b μ r X s) {j : ℕ} (j0 : 0 < j) : Shows b (j * μ) (fun a => j * r a) X s := by
  obtain ⟨d, P, x, y, N, x0, y0, t, e, f, q⟩ := h
  have jj : (j : G) ≠ 0 := by exact_mod_cast j0.ne'
  refine ⟨d, P, x, j * y, N, x0, mul_ne_zero jj y0, t, e, ?_, fun a => by linear_combination (j : G) * q a⟩
  rw [norm2_mul, norm2_nat]; push_cast; linear_combination (j : ℤ) * j * f

/-- If a row annihilates the amplitudes of a page, then this page has no amplitude at the strip. -/
theorem shows_left {μ : ℕ} {r : Fin n → G} {X : Course m} {s : Fin m} (h : Shows b μ r X s) {Z : Finset ℕ} (z : ∑ a, num (r a) * tally (draw (act b)) Z a = 0) :
    tally (draw (act X)) Z s = 0 := by
  obtain ⟨d, P, x, y, N, x0, y0, t, e, f, q⟩ := h
  have y0' : num y ≠ 0 := fun e => y0 (num_inj (e.trans num_zero.symm))
  apply mul_left_cancel₀ y0'
  rw [t, mul_zero, Finset.mul_sum, Finset.sum_congr rfl fun a _ => (by rw [← mul_assoc, ← num_mul, q, num_mul, mul_assoc] : num y * (num (P s a) * tally (draw (act b)) Z a) = num x * (num (r a) * tally (draw (act b)) Z a)),
    ← Finset.mul_sum, z, mul_zero]

/-- **The relative frequency as a function of the row.** -/
noncomputable def val (O : Occupant) (b : Course n) (k : ℕ) (Y : Finset ℕ) (μ : ℕ) (r : Fin n → G) : ℝ :=
  if h : ∃ q : Σ m, Course m × Fin m, Shows b μ r q.2.1 q.2.2 then hit O h.choose.2.1 k h.choose.2.2 Y else 0

theorem val_is (o : Ok b k Y) {μ : ℕ} (μ0 : 0 < μ) {r : Fin n → G} {X : Course m} {s : Fin m} (h : Shows b μ r X s) : Sure fun O => hit O X k s Y = val O b k Y μ r := by
  have e : ∃ q : Σ m, Course m × Fin m, Shows b μ r q.2.1 q.2.2 := ⟨⟨m, X, s⟩, h⟩
  refine (same_row o μ0 h e.choose_spec).mono fun O _ a => ?_
  rw [a, val, dif_pos e]
theorem val_nonneg (O : Occupant) (b : Course n) (k : ℕ) (Y : Finset ℕ) (μ : ℕ) (r : Fin n → G) : 0 ≤ val O b k Y μ r := by
  rw [val]; split_ifs
  · exact hit_nonneg _ _ _ _ _
  · exact le_rfl

/-- **Over a complete system of rows the relative frequencies add up to that of the earlier page.** -/
theorem val_frame (o : Ok b k Y) {M : ℕ} (M0 : 0 < M) {ι : Type} [Fintype ι] (ρ : ι → Fin n → G) (w : ι → ℕ) (h : ∑ i, (w i : G) • outer (ρ i) = ((M * M : ℕ) : G) • 1) :
    (∀ i, w i ≠ 0 → ∃ (m' : ℕ) (V : Course m') (s : Fin m'), Shows b M (ρ i) V s) ∧
      Sure fun O => ∑ i, (w i : ℝ) * val O b k Y M (ρ i) = pageShare O b fun Z => Z = Y := by
  let r : Fin (n + 1) := Fin.last n
  let ρ' : ι → Fin (n + 1) → G := fun i => r.insertNth (α := fun _ => G) 0 (ρ i)
  have rr : ∀ i, ρ' i r = 0 := fun i => Fin.insertNth_apply_same _ _ _
  have rs : ∀ i a, ρ' i (r.succAbove a) = ρ i a := fun i a => Fin.insertNth_apply_succAbove _ _ _ _
  have h' : outer (unit (M : G) r) + ∑ i, (w i : G) • outer (ρ' i) = ((M * M : ℕ) : G) • 1 := by
    ext1 a a'
    rw [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, outer, unit]
    refine Fin.succAboveCases r ?_ (fun i => ?_) a <;> refine Fin.succAboveCases r ?_ (fun j => ?_) a'
    · simp [rr]
    · simp [rr, Fin.succAbove_ne, (Fin.succAbove_ne r j).symm]
    · simp [rr, Fin.succAbove_ne]
    · have := congrFun (congrFun h i) j
      rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply] at this
      simp only [Matrix.smul_apply, smul_eq_mul, outer] at this
      simp only [rs, Fin.succAbove_ne, if_false, star_zero, zero_mul, zero_add, Fin.succAbove_right_inj]
      exact this
  obtain ⟨m', V, d, e, kV, ei, ed, ⟨P, L, N, L0, tP, PP, f, p1, p2⟩, z⟩ := built (b.room r) r M0 ρ' w h'
  have s1 : ∀ p, Shows (b.room r) M (ρ' p.1) V (e p) := fun p => ⟨kV.done, P, L, 1, N, L0, one_ne_zero, tP, PP, f, fun a => by rw [one_mul, p1]⟩
  have s2 : Shows (b.room r) M (unit (M : G) r) V d := ⟨kV.done, P, L, 1, N, L0, one_ne_zero, tP, PP, f, fun a => by rw [one_mul, p2]⟩
  have s1' : ∀ p, Shows b M (ρ p.1) V (e p) := fun p => by
    have := shows_room (s1 p); simp only [rs] at this; exact this
  have D : Done b V := (Done.now.room r).trans kV.done
  have zd : ∀ Z, tally (draw (act V)) Z d = 0 := fun Z => shows_left s2 (Finset.sum_eq_zero fun a _ => by
    by_cases q : a = r
    · subst q; rw [show tally (draw (act (b.room r))) Z r = 0 from (tally_room (draw (act b)) r Z).1, mul_zero]
    · simp [unit, q, num_zero])
  refine ⟨fun i hi => ⟨m', V, e ⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩, s1' _⟩, ?_⟩
  refine (((hit_add (D.ok o)).and (D.share o)).and ((Sure.all fun p => val_is o M0 (s1' p)).and
    ((hit_zero (D.ok o) zd).and (Sure.all fun u : {u // u ≠ d ∧ ∀ p, e p ≠ u} => hit_zero (D.ok o) (z u.1 u.2.1 u.2.2))))).mono fun O _ a => ?_
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := a
  rw [← a2, ← a1, ← Fintype.sum_of_injective e ei (fun p => hit O V k (e p) Y) (fun u => hit O V k u Y) (fun u hu => ?_) fun _ => rfl]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun j _ => a3 ⟨i, j⟩]; simp
  · by_cases q : u = d
    · rw [q]; exact a4
    · exact a5 ⟨u, q, fun p e => hu ⟨p, e⟩⟩
end

end Paper50.InMarks

open Paper50.InMarks in
#print axioms val_frame
