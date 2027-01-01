/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MainForm
import Mathlib.Analysis.Real.Sqrt

/-!
**A Bell–CHSH comparison on the page.** (`theorem26`; the numbers here are those of the names `MainPaper.theoremN`, and not those of the article.)
Two members, of `m` rings and of `n`, are held on `m * n` rings, one for each pair. Each is asked a question of its own. The four answers of the two together are one question of an experiment (`Asked`), so the theorem on how often (`MainForm`) says how often they come, where its one fact is granted.
The bound of twice the root of two is Tsirelson's, by the usual sum of squares.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace MainPaper

open Minimal Minimal.Stages
open Simple (Bits turn Step steps self done val)

variable {m n : ℕ} [Movers]

/-! ## 1. Questions of one member, and of the two together -/

/-- runs merged keep the table exactly when their matrix is unitary, `c` times over -/
theorem keeps_mat (S : Merged n) (c : ℕ) : KeepsTheTable (fun n => Movers.mv n) S c ↔ (mat S)ᴴ * mat S = ((c : ℂ) * c) • 1 := by
  have form : ∀ E H : Fam n, (cross2 (done (Movers.mv n) S E) (done (Movers.mv n) S H) : ℝ) = (star (Stages.num E) ⬝ᵥ ((mat S)ᴴ * mat S) *ᵥ Stages.num H).re / 2 := fun E H => by
    rw [cross_is, ← num_is, ← num_is, ← after_is, ← after_is, num_after, num_after, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  constructor
  · intro h
    have on : ∀ H : Fam n, ((mat S)ᴴ * mat S) *ᵥ Stages.num H = (((c : ℂ) * c) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ Stages.num H := fun H => tests_tell _ _ fun E => by
      have a : ((cross2 (done (Movers.mv n) S E) (done (Movers.mv n) S H) : ℤ) : ℝ) = c * c * cross2 E H := by exact_mod_cast h E H
      rw [form, cross_is, ← num_is, ← num_is] at a
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, show ((c : ℂ) * c) = ((c * c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; linarith
    ext i j
    obtain ⟨H, hH⟩ := Stages.every_number (n := n) (Pi.single j 1)
    have e : Stages.num H = Pi.single j (2 : ℂ) := by rw [hH]; funext r; by_cases q : r = j <;> simp [q]
    have := congrFun (on H) i
    rw [e, mulVec_single, mulVec_single] at this
    simpa using this
  · intro h E H
    have a := form E H
    rw [h, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, show ((c : ℂ) * c) = ((c * c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul] at a
    have b := cross_is E H
    rw [← num_is, ← num_is] at b
    have : ((cross2 (done (Movers.mv n) S E) (done (Movers.mv n) S H) : ℤ) : ℝ) = c * c * cross2 E H := by rw [a, b]; ring
    exact_mod_cast this

/-- **a question of one member:** a merged run that multiplies every score by `c * c`, and then a yes or no by which ring -/
structure Side (n : ℕ) [Movers] where
  S : Merged n
  c : ℕ
  hc : 1 ≤ c
  keeps : KeepsTheTable (fun n => Movers.mv n) S c
  yes : Fin n → Bool

/-- the run of the two together that does what `u` does at the first member and `v` at the second -/
noncomputable def side2 (u : Stages.Run m) (v : Stages.Run n) : Stages.Run (m * n) := (first_is_there n u).choose ++ (second_is_there m v).choose

theorem side2_mat (u : Stages.Run m) (v : Stages.Run n) : mat1 (side2 u v) = beside (mat1 u) (mat1 v) := by
  rw [side2, mat1_append, (at_first_iff _ _).1 (first_is_there n u).choose_spec, (at_second_iff _ _).1 (second_is_there m v).choose_spec, beside_mul, Matrix.one_mul, Matrix.mul_one]

/-- **the two questions put together:** every run of the one with every run of the other -/
noncomputable def together (s : Side m) (t : Side n) : Merged (m * n) := s.S.flatMap fun u => t.S.map fun v => side2 u v

theorem together_mat (s : Side m) (t : Side n) : mat (together s t) = beside (mat s.S) (mat t.S) := by
  have one : ∀ (u : Stages.Run m) (V : Merged n), mat (V.map fun v => side2 u v) = beside (mat1 u) (mat V) := fun u V => by
    induction V with
    | nil => simp [mat, beside_zero_right]
    | cons v V ih => simp only [mat, List.map_cons, List.sum_cons] at ih ⊢; rw [ih, side2_mat, beside_add_right]
  have all : ∀ U : Merged m, mat (U.flatMap fun u => t.S.map fun v => side2 u v) = beside (mat U) (mat t.S) := fun U => by
    induction U with
    | nil => simp [mat, beside_zero_left]
    | cons u U ih => rw [List.flatMap_cons, mat_append, ih, one, ← beside_add_left]; simp [mat]
  exact all s.S

theorem together_keeps (s : Side m) (t : Side n) : KeepsTheTable (fun n => Movers.mv n) (together s t) (s.c * t.c) := by
  rw [keeps_mat, together_mat, beside_star, beside_mul, (keeps_mat _ _).1 s.keeps, (keeps_mat _ _).1 t.keeps, beside_smul, beside_one]
  congr 1; push_cast; ring

/-- which answer: what the first member's ring says, and what the second's says -/
def answer (s : Side m) (t : Side n) (a : Fin (m * n)) : Bool × Bool := (s.yes (finProdFinEquiv.symm a).1, t.yes (finProdFinEquiv.symm a).2)

/-- **the experiment:** begin with a family of the two together, and ask each member its question. There are four answers -/
noncomputable def askBoth (P : Fam (m * n)) (live : self P ≠ 0) (s : Side m) (t : Side n) :
    Asked (fun n => Movers.mv n) (Trial.next (fun n => Movers.mv n) ⟨Unit, inferInstance, fun _ => P⟩ (fun _ => Bool × Bool) (fun _ => answer s t) fun _ => together s t) :=
  .next (.start P live) (fun _ => Bool × Bool) (fun _ => answer s t) (fun _ => together s t) (s.c * t.c) (Nat.mul_pos s.hc t.hc) fun _ => together_keeps s t

/-- the share of an answer -/
noncomputable def shareBoth (P : Fam (m * n)) (s : Side m) (t : Side n) (k : Bool × Bool) : ℝ :=
  shareOf (Trial.next (fun n => Movers.mv n) ⟨Unit, inferInstance, fun _ => P⟩ (fun _ => Bool × Bool) (fun _ => answer s t) fun _ => together s t) ⟨(), k⟩

/-- **an agreement:** the shares of the answers that are alike, less those of the answers that are not -/
noncomputable def agree (P : Fam (m * n)) (s : Side m) (t : Side n) : ℝ := shareBoth P s t (true, true) + shareBoth P s t (false, false) - shareBoth P s t (true, false) - shareBoth P s t (false, true)

/-- **the score:** three agreements, less the fourth -/
noncomputable def bell (P : Fam (m * n)) (s₀ s₁ : Side m) (t₀ t₁ : Side n) : ℝ := agree P s₀ t₀ + agree P s₀ t₁ + agree P s₁ t₀ - agree P s₁ t₁

/-! ## 2. An agreement as a matrix -/

/-- a question as a matrix: one for yes and one less than nought for no, turned as the question turns -/
noncomputable def lean (s : Side n) : Matrix (Fin n) (Fin n) ℂ := ((s.c : ℂ) * s.c)⁻¹ • ((mat s.S)ᴴ * diagonal (fun r => if s.yes r then 1 else -1) * mat s.S)

theorem c_ne (s : Side n) : ((s.c : ℂ) * s.c) ≠ 0 := by have := s.hc; exact mul_ne_zero (by exact_mod_cast (by omega : s.c ≠ 0)) (by exact_mod_cast (by omega : s.c ≠ 0))

theorem lean_herm (s : Side n) : (lean s)ᴴ = lean s := by
  have d : (diagonal (fun r => if s.yes r then (1 : ℂ) else -1))ᴴ = diagonal (fun r => if s.yes r then (1 : ℂ) else -1) := by
    rw [diagonal_conjTranspose]; congr 1; funext r; simp only [Pi.star_apply]; split_ifs <;> simp
  rw [lean, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, d, Matrix.mul_assoc]
  congr 1; simp

theorem lean_square (s : Side n) : lean s * lean s = 1 := by
  have u := (keeps_mat _ _).1 s.keeps
  have u' : mat s.S * (mat s.S)ᴴ = ((s.c : ℂ) * s.c) • 1 := by
    have a : (((s.c : ℂ) * s.c)⁻¹ • (mat s.S)ᴴ) * mat s.S = 1 := by rw [Matrix.smul_mul, u, smul_smul, inv_mul_cancel₀ (c_ne s), one_smul]
    have b := mul_eq_one_comm.mp a
    rw [Matrix.mul_smul] at b
    rw [← b, smul_smul, mul_inv_cancel₀ (c_ne s), one_smul]
  have d : diagonal (fun r => if s.yes r then (1 : ℂ) else -1) * diagonal (fun r => if s.yes r then (1 : ℂ) else -1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext r; split_ifs <;> simp
  rw [lean, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (mat s.S)ᴴ * diagonal (fun r => if s.yes r then (1 : ℂ) else -1) * mat s.S * ((mat s.S)ᴴ * diagonal (fun r => if s.yes r then (1 : ℂ) else -1) * mat s.S) =
    (mat s.S)ᴴ * (diagonal (fun r => if s.yes r then (1 : ℂ) else -1) * (mat s.S * (mat s.S)ᴴ) * diagonal (fun r => if s.yes r then (1 : ℂ) else -1)) * mat s.S by simp only [Matrix.mul_assoc]]
  rw [u', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, d, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, u, smul_smul, smul_smul]
  rw [show ((s.c : ℂ) * s.c)⁻¹ * ((s.c : ℂ) * s.c)⁻¹ * ((s.c : ℂ) * s.c) * ((s.c : ℂ) * s.c) = 1 by have h : (s.c : ℂ) ≠ 0 := left_ne_zero_of_mul (c_ne s); field_simp, one_smul]

/-- the share of any set of answers -/
theorem share_as (P : Fam (m * n)) (live : self P ≠ 0) (s : Side m) (t : Side n) (k : Bool × Bool) :
    shareBoth P s t k = (∑ a, if answer s t a = k then normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) else 0) / ((s.c * t.c : ℝ) ^ 2 * ∑ a, normSq (Stages.num P a)) := by
  classical
  have e : ((self (group (answer s t) k (done (Movers.mv (m * n)) (together s t) P)) : ℤ) : ℝ) = 2 * ∑ a, if answer s t a = k then normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) else 0 := by
    rw [self_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [group_num, ← num_is, ← after_is, num_after, together_mat]
    split_ifs
    · rw [normSq_mul]; norm_num; ring
    · simp
  have all := next_all (fun n => Movers.mv n) ⟨Unit, inferInstance, fun _ => P⟩ (fun _ => Bool × Bool) (fun _ => answer s t) (fun _ => together s t) (s.c * t.c) fun _ => together_keeps s t
  have den : (∑ i : Unit, ((self ((⟨Unit, inferInstance, fun _ => P⟩ : Trial (m * n)).left i) : ℤ) : ℝ)) = (∑ a, normSq (Stages.num P a)) / 2 := by
    rw [Fintype.sum_unique]; exact self_sum P
  rw [den] at all
  have top : shareBoth P s t k = ((self (group (answer s t) k (done (Movers.mv (m * n)) (together s t) P)) : ℤ) : ℝ) / (4 * (s.c * t.c : ℕ) ^ 2 * ((∑ a, normSq (Stages.num P a)) / 2)) := by
    rw [← all]; rfl
  rw [top, e]; push_cast
  rw [show (4 : ℝ) * ((s.c : ℝ) * t.c) ^ 2 * ((∑ a, normSq (Stages.num P a)) / 2) = 2 * (((s.c : ℝ) * t.c) ^ 2 * ∑ a, normSq (Stages.num P a)) by ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- the sum that a matrix makes of a family's number with itself, out of the family's own -/
noncomputable def mean (P : Fam n) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := (star (Stages.num P) ⬝ᵥ A *ᵥ Stages.num P).re / (star (Stages.num P) ⬝ᵥ Stages.num P).re

theorem size_pos (P : Fam n) (live : self P ≠ 0) : 0 < (star (Stages.num P) ⬝ᵥ Stages.num P).re := by
  have h := Simple.self_is P
  have h0 : (0 : ℝ) ≤ self P := self0 P
  have : ((self P : ℤ) : ℝ) ≠ 0 := by exact_mod_cast live
  rw [← num_is] at h
  rcases h0.lt_or_eq with a | a
  · linarith
  · exact absurd a.symm this

/-- **an agreement is the mean of the two questions' matrices beside one another** -/
theorem agree_is (P : Fam (m * n)) (live : self P ≠ 0) (s : Side m) (t : Side n) : agree P s t = mean P (beside (lean s) (lean t)) := by
  have cc : ((s.c * t.c : ℝ) ^ 2) ≠ 0 := by have := s.hc; have := t.hc; positivity
  set M := beside (mat s.S) (mat t.S) with hM
  set v := Stages.num P with hv
  have sg : ∀ a : Fin (m * n), (if s.yes (finProdFinEquiv.symm a).1 then (1 : ℂ) else -1) * (if t.yes (finProdFinEquiv.symm a).2 then (1 : ℂ) else -1) = if (answer s t a).1 = (answer s t a).2 then 1 else -1 := fun a => by
    have b : ∀ x y : Bool, (if x then (1 : ℂ) else -1) * (if y then (1 : ℂ) else -1) = if x = y then 1 else -1 := by rintro ⟨⟩ ⟨⟩ <;> simp
    exact b _ _
  have D : beside (diagonal fun r => if s.yes r then (1 : ℂ) else -1) (diagonal fun r => if t.yes r then (1 : ℂ) else -1) = diagonal fun a => if (answer s t a).1 = (answer s t a).2 then (1 : ℂ) else -1 := by
    ext a b
    simp only [beside, submatrix_apply, kroneckerMap_apply, diagonal_apply]
    by_cases q : a = b
    · subst q; simp only [if_true]; exact sg a
    · rw [if_neg q]
      by_cases q1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · have q2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := fun e => q (finProdFinEquiv.symm.injective (Prod.ext q1 e))
        rw [if_neg q2, mul_zero]
      · rw [if_neg q1, zero_mul]
  have A : beside (lean s) (lean t) = (((s.c * t.c : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ • (Mᴴ * (diagonal fun a => if (answer s t a).1 = (answer s t a).2 then (1 : ℂ) else -1) * M) := by
    rw [lean, lean, beside_smul, ← beside_mul, ← beside_mul, ← beside_star, D]; congr 1; push_cast; rw [← mul_inv]; congr 1; ring
  have num : (star v ⬝ᵥ (Mᴴ * (diagonal fun a => if (answer s t a).1 = (answer s t a).2 then (1 : ℂ) else -1) * M) *ᵥ v).re = ∑ a, (if (answer s t a).1 = (answer s t a).2 then (1 : ℝ) else -1) * normSq ((M *ᵥ v) a) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct, re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_diagonal, Pi.star_apply]
    split_ifs <;> simp [normSq_apply] <;> ring
  rw [mean, A, smul_mulVec, dotProduct_smul, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, num, Simple.size_nonneg]
  simp only [agree, share_as P live, ← hM, ← hv]
  rw [← add_div, ← sub_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, inv_mul_eq_div, div_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases answer s t a with ⟨x, y⟩
  cases x <;> cases y <;> simp

/-! ## 3. What no question passes -/

theorem mean_sub (P : Fam n) (A B : Matrix (Fin n) (Fin n) ℂ) : mean P (A - B) = mean P A - mean P B := by rw [mean, sub_mulVec, dotProduct_sub, sub_re, sub_div]; rfl
theorem mean_add (P : Fam n) (A B : Matrix (Fin n) (Fin n) ℂ) : mean P (A + B) = mean P A + mean P B := by rw [mean, add_mulVec, dotProduct_add, add_re, add_div]; rfl

/-- the sum of squares that keeps the score down -/
theorem squares {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ a₁ b₀ b₁ : Matrix ι ι ℂ} {r : ℂ} (hr : r * r = 2) (h00 : a₀ * b₀ = b₀ * a₀) (h01 : a₀ * b₁ = b₁ * a₀) (h10 : a₁ * b₀ = b₀ * a₁) (h11 : a₁ * b₁ = b₁ * a₁)
    (p₀ : a₀ * a₀ = 1) (p₁ : a₁ * a₁ = 1) (q₀ : b₀ * b₀ = 1) (q₁ : b₁ * b₁ = 1) :
    (2 : ℂ) • ((2 * r) • (1 : Matrix ι ι ℂ) - (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)) =
      r • ((a₀ - (r / 2) • (b₀ + b₁)) * (a₀ - (r / 2) • (b₀ + b₁)) + (a₁ - (r / 2) • (b₀ - b₁)) * (a₁ - (r / 2) • (b₀ - b₁))) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, ← h00, ← h01, ← h10, ← h11, p₀, p₁, q₀, q₁]
  match_scalars <;> first | linear_combination (0 : ℂ) * hr | linear_combination hr | linear_combination -hr | linear_combination (-r / 2) * hr | linear_combination (r / 2) * hr | linear_combination (-r) * hr | linear_combination r * hr

theorem at_most_the_root {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ a₁ b₀ b₁ : Matrix ι ι ℂ} (h00 : a₀ * b₀ = b₀ * a₀) (h01 : a₀ * b₁ = b₁ * a₀) (h10 : a₁ * b₀ = b₀ * a₁) (h11 : a₁ * b₁ = b₁ * a₁)
    (ha₀ : a₀ᴴ = a₀) (ha₁ : a₁ᴴ = a₁) (hb₀ : b₀ᴴ = b₀) (hb₁ : b₁ᴴ = b₁) (p₀ : a₀ * a₀ = 1) (p₁ : a₁ * a₁ = 1) (q₀ : b₀ * b₀ = 1) (q₁ : b₁ * b₁ = 1) :
    (((2 * √2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)).PosSemidef := by
  have hr : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have sq := squares hr h00 h01 h10 h11 p₀ p₁ q₀ q₁
  have sa : ∀ x z : Matrix ι ι ℂ, xᴴ = x → zᴴ = z → ((x - (((√2 : ℝ) : ℂ) / 2) • z) * (x - (((√2 : ℝ) : ℂ) / 2) • z)).PosSemidef := fun x z hx hz => by
    have : (x - (((√2 : ℝ) : ℂ) / 2) • z)ᴴ = x - (((√2 : ℝ) : ℂ) / 2) • z := by
      rw [conjTranspose_sub, conjTranspose_smul, hx, hz, show ((√2 : ℝ) : ℂ) / 2 = ((√2 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
    conv => arg 1; lhs; rw [← this]
    exact posSemidef_conjTranspose_mul_self _
  have p := (sa a₀ (b₀ + b₁) ha₀ (by rw [conjTranspose_add, hb₀, hb₁])).add (sa a₁ (b₀ - b₁) ha₁ (by rw [conjTranspose_sub, hb₀, hb₁]))
  have e : ((2 * √2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁) = (√2 / 2 : ℝ) • ((a₀ - (((√2 : ℝ) : ℂ) / 2) • (b₀ + b₁)) * (a₀ - (((√2 : ℝ) : ℂ) / 2) • (b₀ + b₁)) +
      (a₁ - (((√2 : ℝ) : ℂ) / 2) • (b₀ - b₁)) * (a₁ - (((√2 : ℝ) : ℂ) / 2) • (b₀ - b₁))) := by
    have := congrArg (fun M => (1 / 2 : ℂ) • M) sq
    simp only [smul_smul] at this
    rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this
    rw [show ((2 * √2 : ℝ) : ℂ) = 2 * ((√2 : ℝ) : ℂ) by push_cast; rfl, this, ← Complex.coe_smul]
    congr 1; push_cast; ring
  rw [e]; exact p.smul (by positivity)

theorem mean_le (P : Fam n) (live : self P ≠ 0) (c : ℝ) (B : Matrix (Fin n) (Fin n) ℂ) (h : (((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - B).PosSemidef) : mean P B ≤ c := by
  have h0 := (Complex.le_def.1 (h.dotProduct_mulVec_nonneg (Stages.num P))).1
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, sub_re, re_ofReal_mul, zero_re] at h0
  rw [mean, div_le_iff₀ (size_pos P live)]; linarith

/-- the two questions' matrices, each on its own member -/
theorem apart (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : beside A 1 * beside 1 B = beside A B ∧ beside 1 B * beside A 1 = beside A B := by
  rw [beside_mul, beside_mul]; simp

/-- **no score is more than twice the root of two,** either way, whatever family the two hold and whatever each is asked -/
theorem never_more (P : Fam (m * n)) (live : self P ≠ 0) (s₀ s₁ : Side m) (t₀ t₁ : Side n) : |bell P s₀ s₁ t₀ t₁| ≤ 2 * √2 := by
  have com : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), beside A 1 * beside 1 B = beside 1 B * beside A 1 := fun A B => (apart A B).1.trans (apart A B).2.symm
  have ha : ∀ s : Side m, (beside (lean s) (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = beside (lean s) 1 := fun s => by rw [beside_star, lean_herm, conjTranspose_one]
  have hb : ∀ t : Side n, (beside (1 : Matrix (Fin m) (Fin m) ℂ) (lean t))ᴴ = beside 1 (lean t) := fun t => by rw [beside_star, lean_herm, conjTranspose_one]
  have pa : ∀ s : Side m, beside (lean s) (1 : Matrix (Fin n) (Fin n) ℂ) * beside (lean s) 1 = 1 := fun s => by rw [beside_mul, lean_square, Matrix.one_mul, beside_one]
  have pb : ∀ t : Side n, beside (1 : Matrix (Fin m) (Fin m) ℂ) (lean t) * beside 1 (lean t) = 1 := fun t => by rw [beside_mul, lean_square, Matrix.one_mul, beside_one]
  have e : bell P s₀ s₁ t₀ t₁ = mean P (beside (lean s₀) 1 * beside 1 (lean t₀) + beside (lean s₀) 1 * beside 1 (lean t₁) + beside (lean s₁) 1 * beside 1 (lean t₀) - beside (lean s₁) 1 * beside 1 (lean t₁)) := by
    rw [mean_sub, mean_add, mean_add, (apart _ _).1, (apart _ _).1, (apart _ _).1, (apart _ _).1, bell, agree_is P live, agree_is P live, agree_is P live, agree_is P live]
  have up := mean_le P live _ _ (at_most_the_root (com (lean s₀) (lean t₀)) (com (lean s₀) (lean t₁)) (com (lean s₁) (lean t₀)) (com (lean s₁) (lean t₁)) (ha _) (ha _) (hb _) (hb _) (pa _) (pa _) (pb _) (pb _))
  have down := mean_le P live _ _ (at_most_the_root (a₀ := -beside (lean s₀) 1) (a₁ := -beside (lean s₁) 1) (by rw [neg_mul, mul_neg, com (lean s₀) (lean t₀)]) (by rw [neg_mul, mul_neg, com (lean s₀) (lean t₁)])
    (by rw [neg_mul, mul_neg, com (lean s₁) (lean t₀)]) (by rw [neg_mul, mul_neg, com (lean s₁) (lean t₁)]) (by rw [conjTranspose_neg, ha]) (by rw [conjTranspose_neg, ha]) (hb _) (hb _) (by rw [neg_mul_neg, pa]) (by rw [neg_mul_neg, pa]) (pb _) (pb _))
  rw [abs_le, e]; refine ⟨?_, up⟩
  rw [show -beside (lean s₀) 1 * beside 1 (lean t₀) + -beside (lean s₀) 1 * beside 1 (lean t₁) + -beside (lean s₁) 1 * beside 1 (lean t₀) - -beside (lean s₁) 1 * beside 1 (lean t₁) =
    0 - (beside (lean s₀) 1 * beside 1 (lean t₀) + beside (lean s₀) 1 * beside 1 (lean t₁) + beside (lean s₁) 1 * beside 1 (lean t₀) - beside (lean s₁) 1 * beside 1 (lean t₁)) by noncomm_ring, mean_sub] at down
  have z : mean P (0 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) = 0 := by simp [mean]
  rw [z] at down; linarith

/-! ## 4. What is settled beforehand scores two at most -/

/-- four numbers that lean no further than one -/
theorem four_numbers {x₀ x₁ y₀ y₁ : ℝ} (hx₀ : |x₀| ≤ 1) (hx₁ : |x₁| ≤ 1) (hy₀ : |y₀| ≤ 1) (hy₁ : |y₁| ≤ 1) : |x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁| ≤ 2 := by
  rw [show x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁ = x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) by ring]
  have t : |y₀ + y₁| + |y₀ - y₁| ≤ 2 := by
    rw [abs_le] at hy₀ hy₁
    rcases abs_cases (y₀ + y₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (y₀ - y₁) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith [hy₀.1, hy₀.2, hy₁.1, hy₁.2]
  calc _ ≤ |x₀ * (y₀ + y₁)| + |x₁ * (y₀ - y₁)| := abs_add_le _ _
    _ = |x₀| * |y₀ + y₁| + |x₁| * |y₀ - y₁| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |y₀ + y₁| + 1 * |y₀ - y₁| := by gcongr
    _ ≤ 2 := by linarith

/-- **a list of answers settled beforehand scores two at most.** Each line of the list has a weight, the same whatever is asked, and an answer to each of the four questions -/
theorem a_list_scores_two_at_most {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) (x₀ x₁ y₀ y₁ : ι → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) (hx₁ : ∀ i, |x₁ i| ≤ 1) (hy₀ : ∀ i, |y₀ i| ≤ 1)
    (hy₁ : ∀ i, |y₁ i| ≤ 1) : |∑ i, w i * (x₀ i * y₀ i) + ∑ i, w i * (x₀ i * y₁ i) + ∑ i, w i * (x₁ i * y₀ i) - ∑ i, w i * (x₁ i * y₁ i)| ≤ 2 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |w i * (x₀ i * y₀ i) + w i * (x₀ i * y₁ i) + w i * (x₁ i * y₀ i) - w i * (x₁ i * y₁ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * 2 := Finset.sum_le_sum fun i _ => by
      rw [show w i * (x₀ i * y₀ i) + w i * (x₀ i * y₁ i) + w i * (x₁ i * y₀ i) - w i * (x₁ i * y₁ i) = w i * (x₀ i * y₀ i + x₀ i * y₁ i + x₁ i * y₀ i - x₁ i * y₁ i) by ring, abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (four_numbers (hx₀ i) (hx₁ i) (hy₀ i) (hy₁ i)) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, one, one_mul]

/-- one member alone leans no further than one -/
theorem alone_le (P : Fam n) (live : self P ≠ 0) (t : Side n) : |mean P (lean t)| ≤ 1 := by
  have sq : ∀ σ : ℝ, σ * σ = 1 → (((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (σ : ℂ) • lean t).PosSemidef := fun σ h => by
    have k : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (σ : ℂ) • lean t = (1 / 2 : ℝ) • ((1 - (σ : ℂ) • lean t)ᴴ * (1 - (σ : ℂ) • lean t)) := by
      have hh : (σ : ℂ) * σ = 1 := by exact_mod_cast h
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, lean_herm, Complex.star_def, Complex.conj_ofReal]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hh, lean_square]
      rw [← Complex.coe_smul]; push_cast
      match_scalars <;> first | ring1 | linear_combination (-1 / 2 : ℂ) * hh | linear_combination (1 / 2 : ℂ) * hh
    rw [k]; exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  have a := mean_le P live 1 _ (by simpa using sq 1 (by norm_num))
  have b := mean_le P live 1 _ (sq (-1) (by norm_num))
  have c : mean P (((-1 : ℝ) : ℂ) • lean t) = - mean P (lean t) := by rw [mean, smul_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul, mean]; ring
  rw [c] at b; exact abs_le.2 ⟨by linarith, a⟩

/-- **a pair scores two at most:** a family of the one with a family of the other, whatever each is asked -/
theorem a_pair_scores_two_at_most (F : Fam m) (G : Fam n) (hF : self F ≠ 0) (hG : self G ≠ 0) (live : self (pairs F G) ≠ 0) (s₀ s₁ : Side m) (t₀ t₁ : Side n) : |bell (pairs F G) s₀ s₁ t₀ t₁| ≤ 2 := by
  have e : ∀ (s : Side m) (t : Side n), agree (pairs F G) s t = mean F (lean s) * mean G (lean t) := fun s t => by
    rw [agree_is _ live]
    set f := Stages.num F; set g := Stages.num G
    have h2 : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    have nm : Stages.num (pairs F G) = fun a => f (finProdFinEquiv.symm a).1 * (g (finProdFinEquiv.symm a).2 / (1 + I)) := funext fun a => by rw [num_pairs]; ring
    have form : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), star (Stages.num (pairs F G)) ⬝ᵥ beside A B *ᵥ Stages.num (pairs F G) = (star f ⬝ᵥ A *ᵥ f) * (star g ⬝ᵥ B *ᵥ g) / 2 := fun A B => by
      have mv : beside A B *ᵥ Stages.num (pairs F G) = fun a => (A *ᵥ f) (finProdFinEquiv.symm a).1 * ((B *ᵥ g) (finProdFinEquiv.symm a).2 / (1 + I)) := funext fun a => by
        have k := beside_mulVec A B f (fun j => g j / (1 + I)) a
        rw [nm, k]; congr 1
        rw [show (fun j => g j / (1 + I)) = (1 + I : ℂ)⁻¹ • g from funext fun j => by simp [div_eq_inv_mul], mulVec_smul]; simp [div_eq_inv_mul]
      rw [mv, nm, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, dotProduct, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have two : star (1 + I : ℂ) * (1 + I) = 2 := by rw [Complex.star_def]; apply Complex.ext <;> simp <;> norm_num
      have hs : star (1 + I : ℂ) ≠ 0 := fun h => h2 (by simpa using congrArg star h)
      simp only [Pi.star_apply, Equiv.symm_apply_apply, star_mul', star_div₀]
      rw [show (star (f i) * (star (g j) / star (1 + I))) * ((A *ᵥ f) i * ((B *ᵥ g) j / (1 + I))) = star (f i) * (A *ᵥ f) i * (star (g j) * (B *ᵥ g) j) / (star (1 + I) * (1 + I)) by field_simp, two]
    have real : ∀ {k : ℕ} [Movers] (u : Side k) (v : Fin k → ℂ), (star v ⬝ᵥ lean u *ᵥ v).im = 0 := fun u v => by
      have : star (star v ⬝ᵥ lean u *ᵥ v) = star v ⬝ᵥ lean u *ᵥ v := by
        rw [← star_dotProduct, star_mulVec, lean_herm, ← dotProduct_mulVec]
      exact Complex.conj_eq_iff_im.1 this
    have norm0 : ∀ {k : ℕ} (v : Fin k → ℂ), (star v ⬝ᵥ v).im = 0 := fun v => by rw [dotProduct, im_sum]; exact Finset.sum_eq_zero fun r _ => by simp [mul_comm]
    have one : star (Stages.num (pairs F G)) ⬝ᵥ Stages.num (pairs F G) = (star f ⬝ᵥ f) * (star g ⬝ᵥ g) / 2 := by
      have := form 1 1; rwa [beside_one, one_mulVec, one_mulVec, one_mulVec] at this
    have hf : 0 < (star f ⬝ᵥ f).re := size_pos F hF
    have hg : 0 < (star g ⬝ᵥ g).re := size_pos G hG
    rw [mean, form, one]
    show _ = (star f ⬝ᵥ lean s *ᵥ f).re / (star f ⬝ᵥ f).re * ((star g ⬝ᵥ lean t *ᵥ g).re / (star g ⬝ᵥ g).re)
    rw [show ∀ x y : ℂ, (x * y / 2).re = (x.re * y.re - x.im * y.im) / 2 from fun x y => by rw [show x * y / 2 = ((1 / 2 : ℝ) : ℂ) * (x * y) by push_cast; ring, re_ofReal_mul, mul_re]; ring,
      show ∀ x y : ℂ, (x * y / 2).re = (x.re * y.re - x.im * y.im) / 2 from fun x y => by rw [show x * y / 2 = ((1 / 2 : ℝ) : ℂ) * (x * y) by push_cast; ring, re_ofReal_mul, mul_re]; ring, real s f, norm0 f]
    field_simp; ring
  rw [bell, e, e, e, e]
  exact four_numbers (alone_le F hF _) (alone_le F hF _) (alone_le G hG _) (alone_le G hG _)

/-! ### What the one is asked is not seen by the other -/

/-- what is left, weighed ring by ring on either side -/
theorem weighed (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (f : Fin m → ℝ) (g : Fin n → ℝ) (v : Fin (m * n) → ℂ) :
    ∑ a, f (finProdFinEquiv.symm a).1 * g (finProdFinEquiv.symm a).2 * normSq ((beside A B *ᵥ v) a) = (star v ⬝ᵥ beside (Aᴴ * diagonal (fun i => (f i : ℂ)) * A) (Bᴴ * diagonal (fun j => (g j : ℂ)) * B) *ᵥ v).re := by
  have D : beside (diagonal fun i => (f i : ℂ)) (diagonal fun j => (g j : ℂ)) = diagonal fun a => ((f (finProdFinEquiv.symm a).1 * g (finProdFinEquiv.symm a).2 : ℝ) : ℂ) := by
    ext a b
    simp only [beside, submatrix_apply, kroneckerMap_apply, diagonal_apply]
    by_cases q : a = b
    · subst q; simp
    · rw [if_neg q]
      by_cases q1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · rw [if_neg (show (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 from fun e => q (finProdFinEquiv.symm.injective (Prod.ext q1 e))), mul_zero]
      · rw [if_neg q1, zero_mul]
  rw [← beside_mul, ← beside_mul, ← beside_star, D, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct, re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_diagonal, Pi.star_apply]
  generalize (beside A B *ᵥ v) a = z
  rw [show ∀ r : ℝ, star z * ((r : ℂ) * z) = (r : ℂ) * (star z * z) from fun r => by ring, re_ofReal_mul]
  congr 1; simp [normSq_apply]

theorem not_seen_by_the_first (P : Fam (m * n)) (live : self P ≠ 0) (s : Side m) (t : Side n) (o : Bool) :
    shareBoth P s t (o, true) + shareBoth P s t (o, false) = mean P (beside (((s.c : ℂ) * s.c)⁻¹ • ((mat s.S)ᴴ * diagonal (fun i => ((if s.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat s.S)) 1) := by
  have w := weighed (mat s.S) (mat t.S) (fun i => if s.yes i = o then 1 else 0) (fun _ => 1) (Stages.num P)
  have t1 : (mat t.S)ᴴ * diagonal (fun _ => ((1 : ℝ) : ℂ)) * mat t.S = ((t.c : ℂ) * t.c) • 1 := by
    rw [show (diagonal fun _ => ((1 : ℝ) : ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 by simp, Matrix.mul_one]; exact (keeps_mat _ _).1 t.keeps
  have hs : (s.c : ℝ) ≠ 0 := by have := s.hc; positivity
  have ht : (t.c : ℝ) ≠ 0 := by have := t.hc; positivity
  rw [t1] at w
  rw [share_as P live, share_as P live, ← add_div, ← Finset.sum_add_distrib, mean, ← one_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ), beside_smul, mul_one, smul_mulVec, dotProduct_smul, smul_eq_mul,
    show ((s.c : ℂ) * s.c)⁻¹ = (((s.c * s.c : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, Simple.size_nonneg]
  have b2 : beside ((mat s.S)ᴴ * diagonal (fun i => ((if s.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat s.S) (((t.c : ℂ) * t.c) • (1 : Matrix (Fin n) (Fin n) ℂ)) = (((t.c * t.c : ℝ)) : ℂ) • beside ((mat s.S)ᴴ * diagonal (fun i => ((if s.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat s.S) 1 := by
    conv_lhs => rw [← one_smul ℂ ((mat s.S)ᴴ * diagonal (fun i => ((if s.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat s.S), beside_smul, one_mul]
    push_cast; rfl
  rw [b2, smul_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul] at w
  have l : (∑ a, ((if answer s t a = (o, true) then normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) else 0) + if answer s t a = (o, false) then normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) else 0)) =
      ∑ a : Fin (m * n), (if s.yes (finProdFinEquiv.symm a).1 = o then (1 : ℝ) else 0) * 1 * normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [answer, Prod.mk.injEq]
    by_cases q : s.yes (finProdFinEquiv.symm a).1 = o <;> cases t.yes (finProdFinEquiv.symm a).2 <;> simp [q]
  rw [l, w]; field_simp

theorem not_seen_by_the_second (P : Fam (m * n)) (live : self P ≠ 0) (s : Side m) (t : Side n) (o : Bool) :
    shareBoth P s t (true, o) + shareBoth P s t (false, o) = mean P (beside 1 (((t.c : ℂ) * t.c)⁻¹ • ((mat t.S)ᴴ * diagonal (fun i => ((if t.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat t.S))) := by
  have w := weighed (mat s.S) (mat t.S) (fun _ => 1) (fun i => if t.yes i = o then 1 else 0) (Stages.num P)
  have t1 : (mat s.S)ᴴ * diagonal (fun _ => ((1 : ℝ) : ℂ)) * mat s.S = ((s.c : ℂ) * s.c) • 1 := by
    rw [show (diagonal fun _ => ((1 : ℝ) : ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1 by simp, Matrix.mul_one]; exact (keeps_mat _ _).1 s.keeps
  have hs : (s.c : ℝ) ≠ 0 := by have := s.hc; positivity
  have ht : (t.c : ℝ) ≠ 0 := by have := t.hc; positivity
  rw [t1] at w
  rw [share_as P live, share_as P live, ← add_div, ← Finset.sum_add_distrib, mean, ← one_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ), beside_smul, one_mul, smul_mulVec, dotProduct_smul, smul_eq_mul,
    show ((t.c : ℂ) * t.c)⁻¹ = (((t.c * t.c : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, Simple.size_nonneg]
  have b2 : beside (((s.c : ℂ) * s.c) • (1 : Matrix (Fin m) (Fin m) ℂ)) ((mat t.S)ᴴ * diagonal (fun i => ((if t.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat t.S) = (((s.c * s.c : ℝ)) : ℂ) • beside 1 ((mat t.S)ᴴ * diagonal (fun i => ((if t.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat t.S) := by
    conv_lhs => rw [← one_smul ℂ ((mat t.S)ᴴ * diagonal (fun i => ((if t.yes i = o then 1 else 0 : ℝ) : ℂ)) * mat t.S), beside_smul, mul_one]
    push_cast; rfl
  rw [b2, smul_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul] at w
  have l : (∑ a, ((if answer s t a = (true, o) then normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) else 0) + if answer s t a = (false, o) then normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) else 0)) =
      ∑ a : Fin (m * n), 1 * (if t.yes (finProdFinEquiv.symm a).2 = o then (1 : ℝ) else 0) * normSq ((beside (mat s.S) (mat t.S) *ᵥ Stages.num P) a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [answer, Prod.mk.injEq]
    by_cases q : t.yes (finProdFinEquiv.symm a).2 = o <;> cases s.yes (finProdFinEquiv.symm a).1 <;> simp [q]
  rw [l, w]; field_simp

/-! ## 5. The four questions, and fourteen fifths -/

/-- the exchange of a member's two rings -/
theorem exchange_is : ∃ x : Stages.Run 2, mat1 x = !![0, 1; 1, 0] := by
  obtain ⟨x, hx⟩ := every_move_is_a_run (Equiv.swap (0 : Fin 2) 1)
  refine ⟨x, ?_⟩
  have on : ∀ H : Fam 2, mat1 x *ᵥ Stages.num H = !![0, 1; 1, 0] *ᵥ Stages.num H := fun H => by
    induction H with
    | nil => simp [Stages.num]
    | cons y H ih =>
      rw [show Stages.num (y :: H) = Stages.vec y + Stages.num H by simp [Stages.num], mulVec_add, mulVec_add, ih, ← vec_run, hx]
      congr 1; funext a; fin_cases a <;> simp [Stages.vec, mulVec, dotProduct]
  ext i j
  obtain ⟨H, hH⟩ := Stages.every_number (n := 2) (Pi.single j 1)
  have e : Stages.num H = Pi.single j (2 : ℂ) := by rw [hH]; funext r; by_cases q : r = j <;> simp [q]
  have := congrFun (on H) i
  rw [e, mulVec_single, mulVec_single] at this
  simpa using this

/-- the first ring turned `p` times and the second `q` times. And the same after the exchange -/
def plain (p q : ℕ) : Stages.Run 2 := List.replicate p (.inl 0) ++ List.replicate q (.inl 1)
noncomputable def crossed (p q : ℕ) : Stages.Run 2 := exchange_is.choose ++ plain p q

theorem plain_mat (p q : ℕ) : mat1 (plain p q) = !![I ^ p, 0; 0, I ^ q] := by
  have one : ∀ (r : Fin 2) (k : ℕ), mat1 (List.replicate k (.inl r) : Stages.Run 2) = diagonal fun a => if a = r then I ^ k else 1 := fun r k => by
    induction k with
    | zero => simp [mat1]
    | succ k ih =>
      rw [List.replicate_succ, show (Sum.inl r :: List.replicate k (.inl r) : Stages.Run 2) = [.inl r] ++ List.replicate k (.inl r) from rfl, mat1_append, ih,
        show mat1 ([.inl r] : Stages.Run 2) = diagonal fun a => if a = r then I else 1 by simp [mat1, line, Simple.M1], diagonal_mul_diagonal]
      congr 1; funext a; split_ifs <;> simp [pow_succ]
  rw [plain, mat1_append, one, one, diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_apply]
theorem crossed_mat (p q : ℕ) : mat1 (crossed p q) = !![0, I ^ p; I ^ q, 0] := by
  rw [crossed, mat1_append, exchange_is.choose_spec, plain_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- which ring: yes for the first -/
def first : Fin 2 → Bool := fun r => decide (r = 0)

/-- **the first member's questions.** `Z`: which ring. `X`: four runs, whose matrix is `(1 + i) (1 1; 1 -1)`, and then which ring -/
noncomputable def askZ : Side 2 := ⟨[[]], 1, le_rfl, (keeps_mat _ _).2 (by simp [mat, mat1]), first⟩
theorem X_mat : mat [plain 0 2, crossed 0 0, plain 1 3, crossed 1 1] = (1 + I) • !![(1 : ℂ), 1; 1, -1] := by
  simp only [mat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, plain_mat, crossed_mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
  ring
noncomputable def askX : Side 2 := ⟨[plain 0 2, crossed 0 0, plain 1 3, crossed 1 1], 2, by norm_num, (keeps_mat _ _).2 (by
  rw [X_mat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)), first⟩

/-- **the second member's questions.** Sixteen runs each, whose matrices are `(1 + 3 i) (3 1; -1 3)` and `(1 + 3 i) (3 -1; 1 3)`, and then which ring -/
noncomputable def slant (p q : ℕ) : Merged 2 := (List.range 4).flatMap fun b => let k := min b 1; [plain k k, plain k k, plain k k, crossed (k + p) (k + q)]
theorem slant_mat (p q : ℕ) : mat (slant p q) = (1 + 3 * I) • !![(3 : ℂ), I ^ p; I ^ q, 3] := by
  simp only [slant, mat, show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, plain_mat, crossed_mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_add] <;> ring
noncomputable def askUp : Side 2 := ⟨slant 0 2, 10, by norm_num, (keeps_mat _ _).2 (by
  rw [slant_mat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)), first⟩
noncomputable def askDown : Side 2 := ⟨slant 2 0, 10, by norm_num, (keeps_mat _ _).2 (by
  rw [slant_mat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)), first⟩

/-- **the family: two pairs, merged.** In the one, both members stand fully marked. In the other, both have the second ring turned half round. As a reading of four rings that is all marked, and the middle two turned -/
def twoPairs : Fam (2 * 2) := [fun _ => (true, true), fun a => if a = 0 ∨ a = 3 then (true, true) else (false, false)]
theorem twoPairs_live : self twoPairs ≠ 0 := by decide

theorem lean_Z : lean askZ = !![1, 0; 0, -1] := by
  rw [lean, show mat askZ.S = 1 by simp [askZ, mat, mat1]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [askZ, first, diagonal_apply]
theorem lean_X : lean askX = !![0, 1; 1, 0] := by
  rw [lean, show mat askX.S = _ from X_mat]
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [askX, first, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> norm_num)
theorem lean_up : lean askUp = !![4 / 5, 3 / 5; 3 / 5, -(4 / 5)] := by
  rw [lean, show mat askUp.S = _ from slant_mat 0 2]
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [askUp, first, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> norm_num)
theorem lean_down : lean askDown = !![4 / 5, -(3 / 5); -(3 / 5), -(4 / 5)] := by
  rw [lean, show mat askDown.S = _ from slant_mat 2 0]
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [askDown, first, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> norm_num)

/-- on the two pairs merged, an agreement is half the sum of the products, entry by entry -/
theorem on_two_pairs (A B : Matrix (Fin 2) (Fin 2) ℂ) : mean twoPairs (beside A B) = (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1).re / 2 := by
  have v : ∀ i j : Fin 2, Stages.num twoPairs (finProdFinEquiv (i, j)) = if i = j then 2 * (1 + I) else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [twoPairs, Stages.num, Stages.vec, val, finProdFinEquiv] <;> ring
  have top : ∀ M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ, star (Stages.num twoPairs) ⬝ᵥ M *ᵥ Stages.num twoPairs =
      8 * (M (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 0)) + M (finProdFinEquiv (0, 0)) (finProdFinEquiv (1, 1)) + M (finProdFinEquiv (1, 1)) (finProdFinEquiv (0, 0)) + M (finProdFinEquiv (1, 1)) (finProdFinEquiv (1, 1))) := fun M => by
    have w : star (2 * (1 + I) : ℂ) * (2 * (1 + I)) = 8 := by apply Complex.ext <;> simp <;> norm_num
    simp only [dotProduct, mulVec, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, v]
    simp only [if_true, zero_ne_one, one_ne_zero, if_false, star_zero, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination (M (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 0)) + M (finProdFinEquiv (0, 0)) (finProdFinEquiv (1, 1)) + M (finProdFinEquiv (1, 1)) (finProdFinEquiv (0, 0)) + M (finProdFinEquiv (1, 1)) (finProdFinEquiv (1, 1))) * w
  have bot : star (Stages.num twoPairs) ⬝ᵥ Stages.num twoPairs = 16 := by
    have := top 1; rw [one_mulVec] at this; rw [this]; simp [Matrix.one_apply]; norm_num
  rw [mean, top, bot]
  simp only [beside, submatrix_apply, kroneckerMap_apply, Equiv.symm_apply_apply]
  rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; norm_num; ring

/-- **the four agreements** -/
theorem the_four : agree twoPairs askZ askUp = 4 / 5 ∧ agree twoPairs askZ askDown = 4 / 5 ∧ agree twoPairs askX askUp = 3 / 5 ∧ agree twoPairs askX askDown = -(3 / 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [agree_is _ twoPairs_live, on_two_pairs] <;> simp only [lean_Z, lean_X, lean_up, lean_down] <;> simp <;> norm_num

/-! ## 6. The theorem -/

/-- **A Bell–CHSH comparison.** (a) There are a family of the two together and two questions of each whose score is 14/5. (b) A list of answers settled beforehand, with one set of weights for all four, scores two at most, so none has those agreements. (c) A pair, a family of the one with a family of the other, scores two at most, whatever is asked.
(d) No family and no questions score more than twice the root of two. (e) What the second member is asked makes no difference to the shares of the first member's answers, and the other way about. (f) Where the one fact of the theorem on how often (`MainForm`) is granted, all these shares are rates -/
theorem theorem26 :
    (agree twoPairs askZ askUp = 4 / 5 ∧ agree twoPairs askZ askDown = 4 / 5 ∧ agree twoPairs askX askUp = 3 / 5 ∧ agree twoPairs askX askDown = -(3 / 5) ∧ bell twoPairs askZ askX askUp askDown = 14 / 5) ∧
    (∀ {ι : Type} [Fintype ι] (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∀ x₀ x₁ y₀ y₁ : ι → ℝ, (∀ i, |x₀ i| ≤ 1) → (∀ i, |x₁ i| ≤ 1) → (∀ i, |y₀ i| ≤ 1) → (∀ i, |y₁ i| ≤ 1) →
      |∑ i, w i * (x₀ i * y₀ i) + ∑ i, w i * (x₀ i * y₁ i) + ∑ i, w i * (x₁ i * y₀ i) - ∑ i, w i * (x₁ i * y₁ i)| ≤ 2) ∧
    (∀ (F : Fam m) (G : Fam n), self F ≠ 0 → self G ≠ 0 → self (pairs F G) ≠ 0 → ∀ (s₀ s₁ : Side m) (t₀ t₁ : Side n), |bell (pairs F G) s₀ s₁ t₀ t₁| ≤ 2) ∧
    (∀ P : Fam (m * n), self P ≠ 0 → ∀ (s₀ s₁ : Side m) (t₀ t₁ : Side n), |bell P s₀ s₁ t₀ t₁| ≤ 2 * √2) ∧
    (∀ P : Fam (m * n), self P ≠ 0 → (∀ (s : Side m) (t t' : Side n) (o : Bool), shareBoth P s t (o, true) + shareBoth P s t (o, false) = shareBoth P s t' (o, true) + shareBoth P s t' (o, false)) ∧
      ∀ (s s' : Side m) (t : Side n) (o : Bool), shareBoth P s t (true, o) + shareBoth P s t (false, o) = shareBoth P s' t (true, o) + shareBoth P s' t (false, o)) ∧
    ∀ (w : World fun n => Movers.mv n) (P : Fam (m * n)) (live : self P ≠ 0) (s : Side m) (t : Side n) (k : Bool × Bool), RateOf (fun j => (w.comes (askBoth P live s t) j).2) k (shareBoth P s t k) := by
  obtain ⟨a, b, c, d⟩ := the_four
  refine ⟨⟨a, b, c, d, by rw [bell, a, b, c, d]; norm_num⟩, a_list_scores_two_at_most, fun F G hF hG live => a_pair_scores_two_at_most F G hF hG live, never_more, fun P live => ⟨fun s t t' o => ?_, fun s s' t o => ?_⟩, fun w P live s t k => ?_⟩
  · rw [not_seen_by_the_first P live, not_seen_by_the_first P live]
  · rw [not_seen_by_the_second P live, not_seen_by_the_second P live]
  · have h := w.every_trial_counted joined (askBoth P live s t) ⟨(), k⟩
    refine h.congr fun M => ?_
    congr 3; ext j
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun h => by rw [h], fun h => Sigma.ext rfl (heq_of_eq h)⟩

end MainPaper

#print axioms MainPaper.theorem26
