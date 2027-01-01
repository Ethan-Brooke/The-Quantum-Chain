/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import WhatIsDoneElsewhere
import AnyOtherQuestion
import WhatFollows
import WhatStands
import Mathlib.NumberTheory.Real.Irrational

/-!
# Which answers can be obtained, and how often they occur

Paper 13 assumes four properties of the available answers: the negation of an available answer is available (E1), every
fraction of it is (E2), sums are (E3), and there are enough of them to separate states (E4). It assumes of the chances
that they are additive (P1). In this file these are theorems about the questions of Paper 50.

An answer of a question has a matrix (`AnswerOf`), an effect, from which its share follows for every run.

* `exactly`: an effect is the answer yes of some question if and only if its entries have rational real and imaginary
  parts.
* `negations`, `sums`, `enough`: these effects satisfy (E1), (E3) and (E4).
* `rational_parts`, `not_every_part`: they satisfy (E2) for every rational fraction, and not for every real one.
* `all_four_as_near_as_one_likes`: every effect is approximated by them to arbitrary accuracy, and the set of all
  effects satisfies all four properties.
* `chances_add`: the formula `chance x E` is additive in `E` (P1).
* `how_often_it_comes`, `the_question_does_not_matter`: for a run and a question there is a finite list of courses, and for
  every occupant of the foundation that performs them again and again the relative frequency of an answer is `chance x E`.
  It depends on the matrix of the answer and not on the question to which the answer belongs.

The first part of the file proves an auxiliary theorem. A positive matrix of Gaussian integers, multiplied by a suitable
positive integer, is of the form `Rᴴ * R` with a matrix `R` of Gaussian integers
(`a_positive_table_is_a_square`). The proof is Lagrange's reduction of a form to a sum of squares, together with his
theorem on four squares.
-/

set_option autoImplicit false

section
open Matrix Complex
open scoped ComplexOrder

namespace OnThePage
open Minimal.Stages.Own (G num num_mul num_add num_zero num_sum num_nat num_inj four_squares num_star_mul sq)

theorem num_star (w : G) : num (star w) = star (num w) := by
  simp only [num, Zsqrtd.re_star, Zsqrtd.im_star, star_add, star_mul', Complex.star_def, conj_I, map_intCast]
  push_cast; ring

theorem num_one : num 1 = 1 := by simp [num]

/-- The entries of `Rᴴ * R`. -/
theorem square_entry {ι : Type} [Fintype ι] {n : ℕ} (R : Matrix ι (Fin n) G) (a b : Fin n) : (Rᴴ * R) a b = ∑ j, star (R j a) * R j b := by
  simp [Matrix.mul_apply, conjTranspose_apply]

/-- A multiple of such a matrix by a positive integer is again of this form. -/
theorem taken_times {n : ℕ} {P : Matrix (Fin n) (Fin n) G} {ι : Type} [Fintype ι] {c : ℕ} {R : Matrix ι (Fin n) G} (h : Rᴴ * R = (c : G) • P) (s : ℕ) :
    ∃ R' : Matrix (ι ⊕ ι) (Fin n) G, R'ᴴ * R' = ((c * s : ℕ) : G) • P := by
  obtain ⟨α, β, e⟩ := four_squares s
  refine ⟨of fun j b => Sum.elim (fun i => α * R i b) (fun i => β * R i b) j, ?_⟩
  ext1 a b
  refine (square_entry _ a b).trans ?_
  rw [Fintype.sum_sum_type]
  have t := congrFun (congrFun h a) b
  rw [square_entry] at t
  have one : ∀ γ : G, ∑ i, star (γ * R i a) * (γ * R i b) = (star γ * γ) * ∑ i, star (R i a) * R i b := fun γ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring
  have e' : star α * α + star β * β = (s : G) := by rw [num_star_mul, num_star_mul]; exact_mod_cast congrArg (Int.cast : ℤ → G) e
  simp only [of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [one, one, ← add_mul, e', t, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- **A positive matrix of Gaussian integers is of the form `Rᴴ * R`, up to a positive integer.** -/
theorem a_positive_table_is_a_square : ∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) G), (P.map num).PosSemidef →
    ∃ (ι : Type) (_ : Fintype ι) (c : ℕ) (R : Matrix ι (Fin n) G), 0 < c ∧ Rᴴ * R = (c : G) • P := by
  intro n
  induction n with
  | zero => exact fun P _ => ⟨Empty, inferInstance, 1, of fun e => e.elim, one_pos, by ext1 a; exact a.elim0⟩
  | succ n ih =>
    intro P h
    obtain ⟨B, hB⟩ := Simple.root _ h
    have ent : ∀ a b, num (P a b) = ∑ i, star (B i a) * B i b := fun a b => by
      have := congrFun (congrFun hB a) b
      rw [Matrix.mul_apply] at this
      simpa [conjTranspose_apply] using this.symm
    have her : ∀ a b, star (P a b) = P b a := fun a b => num_inj (by
      rw [num_star, ent, ent, star_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star])
    -- the first diagonal entry
    have im0 : (P 0 0).im = 0 := by
      have := congrArg Zsqrtd.im (her 0 0); rw [Zsqrtd.im_star] at this; omega
    have re0 : ((P 0 0).re : ℝ) = ∑ i, normSq (B i 0) := by
      have := congrArg Complex.re (ent 0 0)
      rw [re_sum] at this
      have l : (num (P 0 0)).re = (P 0 0).re := by simp [num]
      rw [l] at this; rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← normSq_eq_conj_mul_self, ofReal_re]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, P 0 0 = (p : G) := by
      have pos : (0 : ℤ) ≤ (P 0 0).re := by
        have : (0 : ℝ) ≤ (P 0 0).re := by rw [re0]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg _
        exact_mod_cast this
      refine ⟨(P 0 0).re.toNat, Zsqrtd.ext ?_ ?_⟩
      · rw [Zsqrtd.re_natCast, Int.toNat_of_nonneg pos]
      · rw [Zsqrtd.im_natCast, im0]
    rcases Nat.eq_zero_or_pos p with rfl | p0
    · -- if it is zero, the first row is zero
      have col : ∀ i, B i 0 = 0 := fun i => by
        have z : ∑ i, normSq (B i 0) = 0 := by rw [← re0, hp]; simp
        exact normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1 z i (Finset.mem_univ i))
      have row0 : ∀ b, P 0 b = 0 := fun b => num_inj (by rw [ent, num_zero]; exact Finset.sum_eq_zero fun i _ => by rw [col, star_zero, zero_mul])
      have col0 : ∀ b, P b 0 = 0 := fun b => by rw [← her, row0, star_zero]
      obtain ⟨ι, fι, c, R, c0, e⟩ := ih (P.submatrix Fin.succ Fin.succ) (by
        have := h.submatrix (Fin.succ : Fin n → Fin (n + 1)); exact this)
      refine ⟨ι, fι, c, of fun j => (Fin.cons 0 (R j) : Fin (n + 1) → G), c0, ?_⟩
      ext1 a b
      refine (square_entry _ a b).trans ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      simp only [of_apply]
      refine Fin.cases ?_ (fun a => ?_) a
      · simp [row0]
      refine Fin.cases ?_ (fun b => ?_) b
      · simp [col0]
      simp only [Fin.cons_succ]
      have := congrFun (congrFun e a) b
      rw [square_entry, Matrix.smul_apply, smul_eq_mul] at this
      simpa using this
    · -- otherwise the square of the first row is subtracted
      have pc : (p : ℂ) ≠ 0 := by exact_mod_cast p0.ne'
      let Q : Matrix (Fin n) (Fin n) G := of fun a b => (p : G) * P a.succ b.succ - star (P 0 a.succ) * P 0 b.succ
      let D : Matrix (Fin (n + 1)) (Fin n) ℂ := of fun i a => p * B i a.succ - B i 0 * num (P 0 a.succ)
      have num_sub : ∀ v w : G, num (v - w) = num v - num w := fun v w => by
        have := num_add (v - w) w; rw [sub_add_cancel] at this; rw [this]; ring
      have hQ : Q.map num = ((p : ℂ)⁻¹) • (Dᴴ * D) := by
        ext a b
        rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        have e1 : ∀ i, Dᴴ a i * D i b = (p : ℂ) ^ 2 * (star (B i a.succ) * B i b.succ) - p * num (P 0 b.succ) * (star (B i a.succ) * B i 0)
            - p * star (num (P 0 a.succ)) * (star (B i 0) * B i b.succ) + star (num (P 0 a.succ)) * num (P 0 b.succ) * (star (B i 0) * B i 0) := fun i => by
          simp only [D, conjTranspose_apply, of_apply, star_sub, star_mul', star_natCast]; ring
        rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← ent, ← ent, ← ent, ← ent, hp, num_nat]
        have e2 : num (P a.succ 0) = star (num (P 0 a.succ)) := by rw [← her, num_star]
        simp only [Q, of_apply]
        rw [e2, num_sub, num_mul, num_mul, num_nat, num_star]
        field_simp; ring
      have hQp : (Q.map num).PosSemidef := by
        rw [hQ]; exact (posSemidef_conjTranspose_mul_self D).smul (Simple.nat_inv_pos p)
      obtain ⟨ι, fι, c, R, c0, e⟩ := ih Q hQp
      obtain ⟨α, β, sq4⟩ := four_squares c
      have sq4' : star α * α + star β * β = (c : G) := by rw [num_star_mul, num_star_mul]; exact_mod_cast congrArg (Int.cast : ℤ → G) sq4
      refine ⟨Bool ⊕ ι, inferInstance, c * p, of fun j b => Sum.elim (fun t => (if t then α else β) * P 0 b) (fun i => (Fin.cons 0 (R i) : Fin (n + 1) → G) b) j, Nat.mul_pos c0 p0, ?_⟩
      ext1 a b
      refine (square_entry _ a b).trans ?_
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul]
      have first : ∀ a b, star (α * P 0 a) * (α * P 0 b) + star (β * P 0 a) * (β * P 0 b) = (c : G) * (star (P 0 a) * P 0 b) := fun a b => by
        rw [← sq4', star_mul, star_mul]; ring
      simp only [of_apply, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false]
      rw [first]
      push_cast
      refine Fin.cases ?_ (fun a => ?_) a
      · simp [hp]; ring
      refine Fin.cases ?_ (fun b => ?_) b
      · simp [hp, her]; ring
      simp only [Fin.cons_succ]
      have := congrFun (congrFun e a) b
      rw [square_entry, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]; simp only [Q, of_apply]; ring

end OnThePage
end

section
open Matrix Complex
open scoped ComplexOrder

namespace OnThePage
open Paper50 Paper50.InMarks
open Paper13 (IsEffect Negations Parts Sums Enough Additive)
open Minimal.Stages.Own (Asking shares NotAll G num num_mul num_add num_zero num_sum num_nat comesTo full comesTo_full every_measurement_can_be_asked normSq_num sq allOf withSpare)
open Minimal.Stages.Own.Two.Traces (share_of_squares the_squares_leave_none)
open Classical

variable {n m : ℕ} {T : Type} [DecidableEq T] [Fintype T]

/-- The share of an answer with the matrix `E` after the run `x`, by the squares. -/
noncomputable def chance (x : Moments n) (E : Matrix (Fin n) (Fin n) ℂ) : ℝ := (star x.amplitude ⬝ᵥ E *ᵥ x.amplitude).re / (star x.amplitude ⬝ᵥ x.amplitude).re

/-- `E` is the matrix of the answer `o`: for every run the share of `o` is `chance x E`. This condition alone does not
require that `E` is an effect. -/
def AnswerOf (A : Asking n m T) (o : T) (E : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ x : Moments n, NotAll x → A.share shares x o = chance x E

/-- An effect that is the answer yes of some question. -/
def CanBeAsked (E : Matrix (Fin n) (Fin n) ℂ) : Prop := IsEffect ⊤ E ∧ ∃ (m : ℕ) (A : Asking n m Bool), AnswerOf A true E

/-! ## From rows to a question -/

theorem self_re (z : Fin n → ℂ) : (star z ⬝ᵥ z).re = ∑ a, normSq (z a) := by
  rw [dotProduct, re_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, ← normSq_eq_conj_mul_self, ofReal_re]

theorem self_pos {x : Moments n} (h : NotAll x) : 0 < (star x.amplitude ⬝ᵥ x.amplitude).re := by
  rw [self_re]
  obtain ⟨a, ha⟩ := h
  exact Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a, Finset.mem_univ _, normSq_pos.2 ha⟩

/-- A quadratic form that is a sum of squared moduli of rows. -/
theorem form_of_rows {ι : Type} (J : Finset ι) (w : ι → Fin n → ℂ) (c : ℝ) (E : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a b, (c : ℂ) * E a b = ∑ j ∈ J, star (w j a) * w j b) (z : Fin n → ℂ) : c * (star z ⬝ᵥ E *ᵥ z).re = ∑ j ∈ J, normSq (∑ a, w j a * z a) := by
  have e : (c : ℂ) * (star z ⬝ᵥ E *ᵥ z) = ((∑ j ∈ J, normSq (∑ a, w j a * z a) : ℝ) : ℂ) := by
    have l : (c : ℂ) * (star z ⬝ᵥ E *ᵥ z) = ∑ a, ∑ b, star (z a) * ((c : ℂ) * E a b) * z b := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [l, ofReal_sum]
    have r : ∀ j, ((normSq (∑ a, w j a * z a) : ℝ) : ℂ) = ∑ a, ∑ b, star (z a) * (star (w j a) * w j b) * z b := fun j => by
      rw [normSq_eq_conj_mul_self, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [star_mul]; ring
    have r' : ∑ j ∈ J, ((normSq (∑ a, w j a * z a) : ℝ) : ℂ) = ∑ a, ∑ b, ∑ j ∈ J, star (z a) * (star (w j a) * w j b) * z b := by
      rw [Finset.sum_congr (rfl : J = J) fun j _ => r j, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [r']
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h, Finset.mul_sum, Finset.sum_mul]
  have := congrArg Complex.re e
  rwa [re_ofReal_mul, ofReal_re] at this

/-- **Rows of Gaussian integers that form a lossless operation define a question,** and each answer has the matrix
that its rows determine. -/
theorem asked_by_rows [Inhabited T] {ι : Type} [Fintype ι] {c : ℕ} (c0 : 0 < c) (W : Matrix ι (Fin n) G) (hW : Wᴴ * W = (c : G) • (1 : Matrix (Fin n) (Fin n) G)) (tells : ι → T)
    (E : T → Matrix (Fin n) (Fin n) ℂ) (hE : ∀ o a b, (c : ℂ) * E o a b = ∑ j with tells j = o, star (num (W j a)) * num (W j b)) :
    ∃ (k : ℕ) (A : Asking n (k + k) T), ∀ o, AnswerOf A o (E o) := by
  let e := Fintype.equivFin ι
  have hW' : (W.submatrix e.symm id)ᴴ * (W.submatrix e.symm id) = (c : G) • (1 : Matrix (Fin n) (Fin n) G) := by
    rw [← hW]; ext1 a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
    exact Equiv.sum_comp e.symm fun j => star (W j a) * W j b
  obtain ⟨A, hA⟩ := every_measurement_can_be_asked c0 _ hW' fun j => tells (e.symm j)
  refine ⟨_, A, fun o x x0 => ?_⟩
  have cr : (0 : ℝ) < c := by exact_mod_cast c0
  have w : ∀ o, A.weight x.amplitude o = 4 * c ^ 3 * (c * (star x.amplitude ⬝ᵥ E o *ᵥ x.amplitude).re) := fun o => by
    rw [hA, form_of_rows (Finset.univ.filter fun j => tells j = o) (fun j a => num (W j a)) c (E o) (by simpa using hE o)]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Equiv.sum_comp e.symm fun j => if tells j = o then normSq (∑ a, num (W j a) * x.amplitude a) else 0
  have all : ∑ o, A.weight x.amplitude o = 4 * c ^ 3 * (c * (star x.amplitude ⬝ᵥ x.amplitude).re) := by
    have one := form_of_rows Finset.univ (fun j a => num (W j a)) c (1 : Matrix (Fin n) (Fin n) ℂ) (fun a b => by
      have t := congrArg num (congrFun (congrFun hW a) b)
      rw [square_entry, num_sum, Matrix.smul_apply, smul_eq_mul, num_mul, num_nat] at t
      simp only [num_mul, num_star] at t
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) a b = num ((1 : Matrix (Fin n) (Fin n) G) a b) by
        by_cases q : a = b
        · subst q; simp [num_one]
        · simp [q, num_zero]]
      simpa using t.symm) x.amplitude
    rw [Matrix.one_mulVec] at one
    rw [one, Finset.sum_congr rfl fun o _ => hA x.amplitude o, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact Equiv.sum_comp e.symm fun j => normSq (∑ a, num (W j a) * x.amplitude a)
  have s := share_of_squares A x o
  change A.share shares x o = A.weight x.amplitude o / ∑ o, A.weight x.amplitude o at s
  rw [s, w, all, chance]
  have := self_pos x0
  field_simp

/-! ## Effects with rational entries -/

/-- All entries have rational real and imaginary parts. -/
def Rational (E : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ a b, ∃ q r : ℚ, E a b = q + r * I

theorem common_denominator {E : Matrix (Fin n) (Fin n) ℂ} (h : Rational E) : ∃ (D : ℕ) (P : Matrix (Fin n) (Fin n) G), 0 < D ∧ ∀ a b, num (P a b) = D * E a b := by
  choose q r hE using h
  let D : ℕ := ∏ p : Fin n × Fin n, (q p.1 p.2).den * (r p.1 p.2).den
  have D0 : 0 < D := Finset.prod_pos fun p _ => Nat.mul_pos (q p.1 p.2).den_pos (r p.1 p.2).den_pos
  have whole : ∀ t : ℚ, t.den ∣ D → ∃ z : ℤ, (z : ℂ) = D * t := fun t ⟨k, hk⟩ => by
    refine ⟨t.num * k, ?_⟩
    have : ((t.num * k : ℤ) : ℚ) = D * t := by
      rw [hk]; push_cast
      linear_combination -(k : ℚ) * Rat.mul_den_eq_num t
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) this
  have d1 : ∀ a b, (q a b).den ∣ D := fun a b => (Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (q p.1 p.2).den * (r p.1 p.2).den) (Finset.mem_univ (a, b)))
  have d2 : ∀ a b, (r a b).den ∣ D := fun a b => (Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (q p.1 p.2).den * (r p.1 p.2).den) (Finset.mem_univ (a, b)))
  choose u hu using fun a b => whole _ (d1 a b)
  choose v hv using fun a b => whole _ (d2 a b)
  refine ⟨D, of fun a b => ⟨u a b, v a b⟩, D0, fun a b => ?_⟩
  simp only [of_apply, num]
  rw [hu, hv, hE]; ring

theorem rational_can_be_asked {E : Matrix (Fin n) (Fin n) ℂ} (e : IsEffect ⊤ E) (h : Rational E) : CanBeAsked E := by
  obtain ⟨D, P, D0, hP⟩ := common_denominator h
  have D0c : (0 : ℂ) ≤ D := by exact_mod_cast D0.le
  let P' : Matrix (Fin n) (Fin n) G := (D : G) • 1 - P
  have num_sub : ∀ v w : G, num (v - w) = num v - num w := fun v w => by
    have := num_add (v - w) w; rw [sub_add_cancel] at this; rw [this]; ring
  have one : ∀ a b, num ((1 : Matrix (Fin n) (Fin n) G) a b) = (1 : Matrix (Fin n) (Fin n) ℂ) a b := fun a b => by
    by_cases q : a = b
    · subst q; simp [num_one]
    · simp [q, num_zero]
  have hP' : ∀ a b, num (P' a b) = D * (1 - E) a b := fun a b => by
    simp only [P', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [num_sub, num_mul, num_nat, hP, one]; ring
  have p1 : (P.map num).PosSemidef := by
    rw [show P.map num = (D : ℂ) • E by ext1 a b; simp [hP]]; exact e.2.1.smul D0c
  have p2 : (P'.map num).PosSemidef := by
    rw [show P'.map num = (D : ℂ) • (1 - E) by ext1 a b; rw [Matrix.map_apply, hP', Matrix.smul_apply, smul_eq_mul]]; exact e.2.2.smul D0c
  obtain ⟨ι₁, f₁, c₁, R₁, pos₁, e₁⟩ := a_positive_table_is_a_square P p1
  obtain ⟨ι₂, f₂, c₂, R₂, pos₂, e₂⟩ := a_positive_table_is_a_square P' p2
  obtain ⟨S₁, h₁⟩ := taken_times e₁ c₂
  obtain ⟨S₂, h₂⟩ := taken_times e₂ c₁
  let W : Matrix ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) (Fin n) G := of fun j b => Sum.elim (fun i => S₁ i b) (fun i => S₂ i b) j
  have ent₁ : ∀ a b, ∑ i, star (S₁ i a) * S₁ i b = ((c₁ * c₂ : ℕ) : G) * P a b := fun a b => by
    have := congrFun (congrFun h₁ a) b; rwa [square_entry, Matrix.smul_apply, smul_eq_mul] at this
  have ent₂ : ∀ a b, ∑ i, star (S₂ i a) * S₂ i b = ((c₁ * c₂ : ℕ) : G) * P' a b := fun a b => by
    have := congrFun (congrFun h₂ a) b; rwa [square_entry, Matrix.smul_apply, smul_eq_mul, Nat.mul_comm] at this
  have hW : Wᴴ * W = ((c₁ * c₂ * D : ℕ) : G) • (1 : Matrix (Fin n) (Fin n) G) := by
    ext1 a b
    refine (square_entry W a b).trans ?_
    rw [Fintype.sum_sum_type]
    simp only [W, of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [ent₁, ent₂, ← mul_add]
    simp only [P', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  obtain ⟨k, A, hA⟩ := asked_by_rows (T := Bool) (Nat.mul_pos (Nat.mul_pos pos₁ pos₂) D0) W hW (Sum.elim (fun _ => true) fun _ => false)
    (fun t => if t then E else 1 - E) (fun o a b => by
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      have s : ∀ {ι : Type} [Fintype ι] (S : Matrix ι (Fin n) G), ∑ i, star (num (S i a)) * num (S i b) = num (∑ i, star (S i a) * S i b) := fun S => by
        rw [num_sum]; exact Finset.sum_congr rfl fun i _ => by rw [num_mul, num_star]
      cases o
      · simp only [W, of_apply, Sum.elim_inl, Sum.elim_inr, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false, Finset.sum_const_zero, zero_add]
        rw [s, ent₂, num_mul, num_nat, hP']; push_cast; ring
      · simp only [W, of_apply, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, Finset.sum_const_zero, add_zero]
        rw [s, ent₁, num_mul, num_nat, hP]; push_cast; ring)
  exact ⟨e, _, A, by simpa using hA true⟩

/-! ## The converse -/

theorem comes_to_whole (l : List (Bool × Bool)) : ∃ w : G, comesTo l = num w := by
  induction l with
  | nil => exact ⟨0, by simp [comesTo, num_zero]⟩
  | cons p l ih =>
    obtain ⟨w, h⟩ := ih
    refine ⟨⟨if p.1 then 1 else -1, if p.2 then 1 else -1⟩ + w, ?_⟩
    rw [num_add, ← h]
    have : comesTo (p :: l) = Simple.val p + comesTo l := by simp [comesTo]
    rw [this]; congr 1
    rcases p with ⟨_ | _, _ | _⟩ <;> simp [Simple.val, num]

omit [Fintype T] in
theorem share_rational (A : Asking n m T) (o : T) (x : Moments n) : ∃ q : ℚ, A.share shares x o = q := by
  have one : ∀ {k : ℕ} (y : Fin k → List (Bool × Bool)) s, ∃ q : ℚ, shares y s = q := fun y s => by
    choose w hw using fun s => comes_to_whole (y s)
    refine ⟨((sq (w s) : ℤ) : ℚ) / ((∑ t, sq (w t) : ℤ) : ℚ), ?_⟩
    unfold shares
    simp only [hw, normSq_num]; push_cast; rfl
  choose q hq using fun s => one (allOf A.doings (withSpare m x)) s
  exact ⟨∑ s with A.answer s = o, q s, by unfold Asking.share; push_cast; exact Finset.sum_congr rfl fun s _ => hq s⟩

theorem only_rational {E : Matrix (Fin n) (Fin n) ℂ} (h : CanBeAsked E) : Rational E := by
  obtain ⟨⟨-, pos, -⟩, m, A, hA⟩ := h
  have her : ∀ a b, star (E a b) = E b a := fun a b => pos.1.apply b a
  have form : ∀ z : Fin n → G, ∃ q : ℚ, (star (fun a => num (z a)) ⬝ᵥ E *ᵥ fun a => num (z a)).re = q := fun z => by
    by_cases q : ∃ a, z a ≠ 0
    · have live : NotAll (full z) := by
        obtain ⟨a, ha⟩ := q
        exact ⟨a, by rw [comesTo_full]; exact mul_ne_zero Minimal.Stages.Own.one_I fun e => ha (Minimal.Stages.Own.num_inj (e.trans num_zero.symm))⟩
      obtain ⟨q, hq⟩ := share_rational A true (full z)
      have amp : Moments.amplitude (full z) = (1 + I) • fun a => num (z a) := funext fun a => comesTo_full z a
      have c := (hA _ live).symm.trans hq
      have p := self_pos live
      unfold chance at c
      rw [amp] at c p
      have two : ∀ v : Fin n → ℂ, (star ((1 + I) • fun a => num (z a)) ⬝ᵥ (1 + I) • v) = 2 * (star (fun a => num (z a)) ⬝ᵥ v) := fun v => by
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
        congr 1
        simp only [Complex.star_def, map_add, map_one, conj_I]; linear_combination -I_mul_I
      rw [Matrix.mulVec_smul, two, two] at c
      rw [two] at p
      have t : ∀ w : ℂ, (2 * w).re = 2 * w.re := fun w => by simp
      rw [t, t, mul_div_mul_left _ _ two_ne_zero] at c
      rw [t, self_re] at p
      rw [self_re] at c
      refine ⟨q * ((∑ a, sq (z a) : ℤ) : ℚ), ?_⟩
      have s : ∑ a, normSq (num (z a)) = ((∑ a, sq (z a) : ℤ) : ℝ) := by push_cast; exact Finset.sum_congr rfl fun a _ => normSq_num _
      rw [s] at c p
      have p' : ((∑ a, sq (z a) : ℤ) : ℝ) ≠ 0 := by intro e; rw [e] at p; simp at p
      rw [div_eq_iff p'] at c
      rw [c]; push_cast; ring
    · push Not at q
      refine ⟨0, ?_⟩
      rw [show (fun a => num (z a)) = (0 : Fin n → ℂ) from funext fun a => by rw [q, num_zero]; rfl]; simp
  have at_two : ∀ (a b : Fin n) (u v : G), (star (fun c => num ((Pi.single a u + Pi.single b v : Fin n → G) c)) ⬝ᵥ E *ᵥ fun c => num ((Pi.single a u + Pi.single b v : Fin n → G) c)) =
      star (num u) * E a a * num u + star (num u) * E a b * num v + star (num v) * E b a * num u + star (num v) * E b b * num v := fun a b u v => by
    have e : (fun c => num ((Pi.single a u + Pi.single b v : Fin n → G) c)) = Pi.single a (num u) + Pi.single b (num v) := by
      funext c
      rw [Pi.add_apply, num_add, Pi.add_apply]
      congr 1
      · by_cases q : c = a
        · subst q; simp
        · simp [q, num_zero]
      · by_cases q : c = b
        · subst q; simp
        · simp [q, num_zero]
    rw [e, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have s : ∀ (a b : Fin n) (p q : ℂ), star (Pi.single a p : Fin n → ℂ) ⬝ᵥ E *ᵥ Pi.single b q = star p * E a b * q := fun a b p q => by
      rw [Matrix.mulVec_single, show star (Pi.single a p : Fin n → ℂ) = Pi.single a (star p) from by
        funext c; by_cases q : c = a
        · subst q; simp
        · simp [q], single_dotProduct]
      simp [Matrix.col_apply]; ring
    rw [s, s, s, s]; ring
  have num_i : num (⟨0, 1⟩ : G) = I := by simp [num]
  have diag : ∀ a, ∃ q : ℚ, E a a = q := fun a => by
    obtain ⟨q, hq⟩ := form (Pi.single a 1 + Pi.single a 0)
    rw [at_two, num_one, num_zero] at hq
    have im : (E a a).im = 0 := by have := congrArg Complex.im (her a a); simp at this; linarith
    refine ⟨q, Complex.ext ?_ (by simpa using im)⟩
    simpa using hq
  intro a b
  obtain ⟨p, hp⟩ := diag a
  obtain ⟨p', hp'⟩ := diag b
  obtain ⟨q, hq⟩ := form (Pi.single a 1 + Pi.single b 1)
  obtain ⟨r, hr⟩ := form (Pi.single a 1 + Pi.single b ⟨0, 1⟩)
  rw [at_two, num_one, hp, hp', ← her a b] at hq
  rw [at_two, num_one, num_i, hp, hp', ← her a b] at hr
  refine ⟨(q - p - p') / 2, -(r - p - p') / 2, Complex.ext ?_ ?_⟩
  · simp at hq; simp; linarith
  · simp at hr; simp; linarith

/-- **An effect is the answer yes of some question if and only if its entries are rational.** -/
theorem exactly {E : Matrix (Fin n) (Fin n) ℂ} : CanBeAsked E ↔ IsEffect ⊤ E ∧ Rational E :=
  ⟨fun h => ⟨h.1, only_rational h⟩, fun h => rational_can_be_asked h.1 h.2⟩

/-! ## The four properties, exactly -/

theorem rational_one : Rational (1 : Matrix (Fin n) (Fin n) ℂ) := fun a b => by
  by_cases q : a = b
  · exact ⟨1, 0, by subst q; simp⟩
  · exact ⟨0, 0, by simp [q]⟩
theorem Rational.add {E F : Matrix (Fin n) (Fin n) ℂ} (h : Rational E) (k : Rational F) : Rational (E + F) := fun a b => by
  obtain ⟨q, r, e⟩ := h a b; obtain ⟨q', r', e'⟩ := k a b
  exact ⟨q + q', r + r', by rw [Matrix.add_apply, e, e']; push_cast; ring⟩
theorem Rational.smul {E : Matrix (Fin n) (Fin n) ℂ} (h : Rational E) (t : ℚ) : Rational ((t : ℂ) • E) := fun a b => by
  obtain ⟨q, r, e⟩ := h a b
  exact ⟨t * q, t * r, by rw [Matrix.smul_apply, e, smul_eq_mul]; push_cast; ring⟩
theorem Rational.sub {E F : Matrix (Fin n) (Fin n) ℂ} (h : Rational E) (k : Rational F) : Rational (E - F) := by
  have := h.add (k.smul (-1)); rwa [show E + ((-1 : ℚ) : ℂ) • F = E - F by push_cast; rw [neg_smul, one_smul, sub_eq_add_neg]] at this

/-- (E1), exactly. -/
theorem negations : Negations {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} := by
  refine ⟨exactly.2 ⟨⟨trivial, PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩, rational_one⟩, fun E h => ?_⟩
  obtain ⟨⟨-, a, b⟩, r⟩ := exactly.1 h
  exact exactly.2 ⟨⟨trivial, b, by rwa [sub_sub_cancel]⟩, rational_one.sub r⟩

/-- (E3), exactly. -/
theorem sums : Sums {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} := fun E hE F hF le => by
  obtain ⟨⟨-, a, -⟩, r⟩ := exactly.1 hE
  obtain ⟨⟨-, a', -⟩, r'⟩ := exactly.1 hF
  exact exactly.2 ⟨⟨trivial, a.add a', le⟩, r.add r'⟩

/-- (E2), exactly, for every rational fraction. -/
theorem rational_parts {E : Matrix (Fin n) (Fin n) ℂ} (h : CanBeAsked E) (t : ℚ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : CanBeAsked ((t : ℂ) • E) := by
  obtain ⟨⟨-, a, b⟩, r⟩ := exactly.1 h
  have p : (0 : ℂ) ≤ (t : ℂ) := by have : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast t0
                                   simpa using (Complex.zero_le_real.2 this)
  have p' : (0 : ℂ) ≤ ((1 - t : ℚ) : ℂ) := by have : (0 : ℝ) ≤ ((1 - t : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.2 t1
                                              simpa using (Complex.zero_le_real.2 this)
  refine exactly.2 ⟨⟨trivial, a.smul p, ?_⟩, r.smul t⟩
  have := (b.smul p).add (PosSemidef.one.smul p')
  convert this using 1
  rw [smul_sub]; push_cast; rw [sub_smul, one_smul]; abel

/-- (E2) does not hold exactly for every real fraction: the fraction `1/√2` of the certain answer is not the answer of
any question. -/
theorem not_every_part (n0 : 0 < n) : ¬ Parts {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} := fun h => by
  have s2 : (0 : ℝ) < √2 := by positivity
  have k := h 1 negations.1 (√2)⁻¹ (by positivity) (inv_le_one_of_one_le₀ (by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)))
  obtain ⟨q, r, e⟩ := only_rational k ⟨0, n0⟩ ⟨0, n0⟩
  have e' := congrArg Complex.re e
  simp at e'
  exact irrational_sqrt_two ⟨2 * q, by push_cast; rw [← e']; ring⟩

open Minimal.Stages in

/-- (E4), exactly. -/
theorem enough : Enough ⊤ {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} := fun H _ hH => by
  let _ : Movers := aMoverForEachTwo
  refine Submodule.span_le.2 ?_ (effects_span H hH)
  rintro _ ⟨u, rfl⟩
  refine Submodule.subset_span (exactly.2 ⟨⟨trivial, asks_pos _ _, ?_⟩, ?_⟩)
  · have e : 1 - asks 4 (asEvent 1 [u]) = (1 / 4 : ℂ) • ((1 - mat1 u)ᴴ * (1 - mat1 u)) := by
      rw [effect_is, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, mat1_unitary]
      simp only [Matrix.one_mul, Matrix.mul_one]
      module
    rw [e]
    have q : (0 : ℂ) ≤ 1 / 4 := by simp
    exact (posSemidef_conjTranspose_mul_self _).smul q
  · obtain ⟨X, hX⟩ := mat_whole [u]
    rw [mat_single] at hX
    have r : Rational (mat1 u) := fun a b => ⟨(X a b).re, (X a b).im, by rw [← hX, Matrix.map_apply, GaussianInt.toComplex_def]; push_cast; rfl⟩
    have r' : Rational (mat1 u)ᴴ := fun a b => by
      obtain ⟨q, t, e⟩ := r b a
      exact ⟨q, -t, by rw [conjTranspose_apply, e]; simp⟩
    change Rational (asks 4 (asEvent 1 [u]))
    rw [effect_is]
    have := ((rational_one.smul 2).add (r.add r')).smul (1 / 4)
    convert this using 2 <;> push_cast <;> rfl

/-! ## The four properties, to arbitrary accuracy -/

open Minimal.Stages in
theorem weigh_whole [Movers] (V : Event n) : Rational (weigh V) := by
  induction V with
  | nil => exact fun a b => ⟨0, 0, by simp [weigh]⟩
  | cons S V ih =>
    have e : weigh (S :: V) = (mat S)ᴴ * mat S + weigh V := by simp [weigh]
    rw [e]
    refine Rational.add (fun a b => ?_) ih
    obtain ⟨X, hX⟩ := mat_whole S
    have h : ((mat S)ᴴ * mat S) a b = GaussianInt.toComplex ((Xᴴ * X) a b) := by
      rw [← hX, ← map_adj, ← Matrix.map_mul, Matrix.map_apply]
    exact ⟨((Xᴴ * X) a b).re, ((Xᴴ * X) a b).im, by rw [h, GaussianInt.toComplex_def]; push_cast; rfl⟩

open Minimal.Stages in
theorem near_to_one_that_can {E : Matrix (Fin n) (Fin n) ℂ} (e : IsEffect ⊤ E) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ E', CanBeAsked E' ∧ ∀ a b, ‖E' a b - E a b‖ < δ := by
  let _ : Movers := aMoverForEachTwo
  obtain ⟨B, hB⟩ := Simple.root E e.2.1
  obtain ⟨C, hC⟩ := Simple.root (1 - E) e.2.2
  obtain ⟨N, V, N1, one, cl, -⟩ := Simple.approached (joined n) 1 1 (fun x _ => if x = 0 then B else C) (by simp [Fin.sum_univ_two, hB, hC]) δ δ0
  let M : Matrix (Fin n) (Fin n) ℂ := 1 - (asks N (V 0) + asks N (V 1))
  have flat : ∀ P : Fam n, (star (num P) ⬝ᵥ M *ᵥ num P).re = 0 := fun P => by
    by_cases q : num P = 0
    · rw [q]; simp
    have live : Live [P] := ⟨P, by simp, q⟩
    have s := one [P] live
    rw [Fin.sum_univ_two] at s
    change share N (V 0) [P] + share N (V 1) [P] = 1 at s
    rw [share_single _ _ _ q, share_single _ _ _ q, ← add_div, div_eq_one_iff_eq] at s
    · simp only [M, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_add, sub_re, add_re]
      linarith
    · rw [self_re]
      obtain ⟨a, ha⟩ := Function.ne_iff.1 q
      exact (Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a, Finset.mem_univ _, normSq_pos.2 ha⟩).ne'
  have hM : M.IsHermitian := PosSemidef.one.1.sub ((asks_pos _ _).1.add (asks_pos _ _).1)
  have p1 : M.PosSemidef := form_tells M hM fun P => (flat P).ge
  have p2 : (-M).PosSemidef := form_tells (-M) hM.neg fun P => by rw [Matrix.neg_mulVec, dotProduct_neg, neg_re, flat, neg_zero]
  have z : M = 0 := by
    have t1 := p1.trace_nonneg
    have t2 := p2.trace_nonneg
    rw [trace_neg] at t2
    exact p1.trace_eq_zero_iff.1 (le_antisymm (neg_nonneg.1 t2) t1)
  have z' : 1 - asks N (V 0) = asks N (V 1) := by have := sub_eq_zero.1 z; rw [this]; abel
  refine ⟨asks N (V 0), exactly.2 ⟨⟨trivial, asks_pos _ _, by rw [z']; exact asks_pos _ _⟩, ?_⟩, fun a b => ?_⟩
  · have := (weigh_whole (V 0)).smul (N : ℚ)⁻¹
    convert this using 1
    unfold asks; push_cast; rfl
  · have := cl 0 a b
    simp only [if_true, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, hB] at this
    exact this

/-- The effects that are approximated to arbitrary accuracy. -/
def AsNear (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {E | IsEffect ⊤ E ∧ ∀ δ : ℝ, 0 < δ → ∃ E', CanBeAsked E' ∧ ∀ a b, ‖E' a b - E a b‖ < δ}

theorem as_near_is_every_effect (n : ℕ) : AsNear n = {E | IsEffect ⊤ E} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ δ0 => near_to_one_that_can h δ0⟩⟩

/-- **(E1) to (E4), for the effects that are approximated to arbitrary accuracy.** These are all effects. -/
theorem all_four_as_near_as_one_likes (n : ℕ) : (∀ E ∈ AsNear n, IsEffect ⊤ E) ∧ Negations (AsNear n) ∧ Parts (AsNear n) ∧ Sums (AsNear n) ∧ Enough ⊤ (AsNear n) :=
  (Paper13.answers_group ⊤ (AsNear n)).2 (as_near_is_every_effect n)

/-! ## Relative frequencies -/

/-- **(P1).** The formula is additive. -/
theorem chances_add {x : Moments n} (x0 : NotAll x) : Additive ⊤ (chance x) := by
  have p := self_pos x0
  refine ⟨fun E h => div_nonneg ?_ p.le, ?_, fun E F _ _ _ => ?_⟩
  · exact (Complex.le_def.1 (h.2.1.dotProduct_mulVec_nonneg _)).1
  · unfold chance; rw [Matrix.one_mulVec]; exact div_self p.ne'
  · unfold chance; rw [Matrix.add_mulVec, dotProduct_add, add_re, add_div]

/-- **An answer occurs as often as its matrix states,** for every occupant of the foundation that performs a certain
finite list of courses again and again. To repeat the question alone is not sufficient. -/
theorem how_often_it_comes (A : Asking n m T) (o : T) (E : Matrix (Fin n) (Fin n) ℂ) (h : AnswerOf A o E) (x : Moments n) (x0 : NotAll x) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → O.Again (put A x) ∧
      FoundAmong O (put A x) (fun s => A.answer s = o) (chance x E) := by
  obtain ⟨L, f, l⟩ := every_answer A x x0
  exact ⟨L, f, fun O W P => ⟨(l O W P).1, h x x0 ▸ (l O W P).2 o⟩⟩

/-- **The question is immaterial.** If answers of two questions have the same matrix, they occur equally often after
the same run, for every occupant that performs a certain finite list. -/
theorem the_question_does_not_matter {m' : ℕ} {T' : Type} [DecidableEq T'] [Fintype T'] (A : Asking n m T) (o : T) (A' : Asking n m' T') (o' : T')
    (E : Matrix (Fin n) (Fin n) ℂ) (h : AnswerOf A o E) (h' : AnswerOf A' o' E) (x : Moments n) (x0 : NotAll x) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∃ r : ℝ,
      FoundAmong O (put A x) (fun s => A.answer s = o) r ∧ FoundAmong O (put A' x) (fun s => A'.answer s = o') r := by
  obtain ⟨L, f, l⟩ := how_often_it_comes A o E h x x0
  obtain ⟨L', f', l'⟩ := how_often_it_comes A' o' E h' x x0
  exact ⟨L ++ L', fun p hp => (List.mem_append.1 hp).elim (f p) (f' p), fun O W P => ⟨_, (l O W fun p hp => P p (List.mem_append_left _ hp)).2,
    (l' O W fun p hp => P p (List.mem_append_right _ hp)).2⟩⟩

/-- **Additivity of relative frequencies.** Three questions have answers with the matrices `E`, `F` and `E + F`. The
third occurs as often as the first two together. -/
theorem how_often_adds {m₁ m₂ m₃ : ℕ} {T₁ T₂ T₃ : Type} [DecidableEq T₁] [Fintype T₁] [DecidableEq T₂] [Fintype T₂] [DecidableEq T₃] [Fintype T₃]
    (A₁ : Asking n m₁ T₁) (o₁ : T₁) (A₂ : Asking n m₂ T₂) (o₂ : T₂) (A₃ : Asking n m₃ T₃) (o₃ : T₃) (E F : Matrix (Fin n) (Fin n) ℂ)
    (h₁ : AnswerOf A₁ o₁ E) (h₂ : AnswerOf A₂ o₂ F) (h₃ : AnswerOf A₃ o₃ (E + F)) (x : Moments n) (x0 : NotAll x) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∃ r₁ r₂ : ℝ,
      FoundAmong O (put A₁ x) (fun s => A₁.answer s = o₁) r₁ ∧ FoundAmong O (put A₂ x) (fun s => A₂.answer s = o₂) r₂ ∧
      FoundAmong O (put A₃ x) (fun s => A₃.answer s = o₃) (r₁ + r₂) := by
  obtain ⟨L₁, f₁, l₁⟩ := how_often_it_comes A₁ o₁ E h₁ x x0
  obtain ⟨L₂, f₂, l₂⟩ := how_often_it_comes A₂ o₂ F h₂ x x0
  obtain ⟨L₃, f₃, l₃⟩ := how_often_it_comes A₃ o₃ (E + F) h₃ x x0
  refine ⟨L₁ ++ (L₂ ++ L₃), fun p hp => (List.mem_append.1 hp).elim (f₁ p) fun hp => (List.mem_append.1 hp).elim (f₂ p) (f₃ p), fun O W P =>
    ⟨_, _, (l₁ O W fun p hp => P p (List.mem_append_left _ hp)).2, (l₂ O W fun p hp => P p (List.mem_append_right _ (List.mem_append_left _ hp))).2, ?_⟩⟩
  have := (l₃ O W fun p hp => P p (List.mem_append_right _ (List.mem_append_right _ hp))).2
  have e : chance x (E + F) = chance x E + chance x F := by unfold chance; rw [Matrix.add_mulVec, dotProduct_add, add_re, add_div]
  rwa [e] at this

/-- **Every answer has such a matrix,** and the matrices of the answers of one question add up to the identity. -/
theorem every_answer_has_a_matrix (A : Asking n m T) : ∃ E : T → Matrix (Fin n) (Fin n) ℂ, (∀ o, CanBeAsked (E o)) ∧ ∑ o, E o = 1 ∧ ∀ o, AnswerOf A o (E o) := by
  obtain ⟨B, c, hc, hB⟩ := the_squares_leave_none.every_question A
  have sumform : ∀ v : Fin n → ℂ, ∑ o, (star v ⬝ᵥ ((B o)ᴴ * B o) *ᵥ v).re = c * (star v ⬝ᵥ v).re := fun v => by
    rw [← re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hc, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul]
  have nn : ∀ (v : Fin n → ℂ) o, 0 ≤ (star v ⬝ᵥ ((B o)ᴴ * B o) *ᵥ v).re := fun v o => (Complex.le_def.1 ((posSemidef_conjTranspose_mul_self (B o)).dotProduct_mulVec_nonneg v)).1
  have pos : ∀ x : Moments n, NotAll x → 0 < c := fun x x0 => by
    have p := self_pos x0
    have c0 : 0 ≤ c := by
      have := sumform x.amplitude ▸ Finset.sum_nonneg fun o _ => nn x.amplitude o
      exact nonneg_of_mul_nonneg_left this p
    refine lt_of_le_of_ne c0 fun e => ?_
    have z : ∀ o, A.share shares x o = 0 := fun o => by
      rw [hB x x0 o]
      change _ / ∑ o, (star x.amplitude ⬝ᵥ ((B o)ᴴ * B o) *ᵥ x.amplitude).re = 0
      rw [sumform, ← e, zero_mul, div_zero]
    have one : ∑ o, A.share shares x o = 1 := by
      unfold Asking.share
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      exact the_squares_leave_none.one _ _ (Minimal.Stages.Own.Two.still_there A.lossless (spare_live x0 m))
    rw [Finset.sum_congr rfl fun o _ => z o] at one; simp at one
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · refine ⟨fun _ => 0, fun o => exactly.2 ⟨⟨trivial, PosSemidef.zero, by rw [show (1 - 0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 from Subsingleton.elim _ _]; exact PosSemidef.zero⟩, fun a => a.elim0⟩, Subsingleton.elim _ _, fun o x ⟨a, _⟩ => a.elim0⟩
  have c0 : 0 < c := pos (fun _ => [(true, true)]) ⟨⟨0, n0⟩, by
    intro h; have := congrArg Complex.re h; simp [comesTo, Simple.val] at this⟩
  have ci : (0 : ℂ) ≤ ((c⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (inv_nonneg.2 c0.le)
  have all : ∑ o, ((c⁻¹ : ℝ) : ℂ) • ((B o)ᴴ * B o) = 1 := by
    rw [← Finset.smul_sum, hc, smul_smul, ← ofReal_mul, inv_mul_cancel₀ c0.ne', ofReal_one, one_smul]
  have ans : ∀ o, AnswerOf A o (((c⁻¹ : ℝ) : ℂ) • ((B o)ᴴ * B o)) := fun o x x0 => by
    rw [hB x x0 o]
    change (star x.amplitude ⬝ᵥ ((B o)ᴴ * B o) *ᵥ x.amplitude).re / ∑ o, (star x.amplitude ⬝ᵥ ((B o)ᴴ * B o) *ᵥ x.amplitude).re = _
    rw [sumform, chance, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul]
    have := (self_pos x0).ne'
    field_simp
  refine ⟨_, fun o => ⟨⟨trivial, (posSemidef_conjTranspose_mul_self _).smul ci, ?_⟩, m, ⟨A.doings, A.lossless, fun s => decide (A.answer s = o)⟩, fun x x0 => ?_⟩, all, ans⟩
  · rw [← all, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), add_sub_cancel_left]
    exact posSemidef_sum _ fun i _ => (posSemidef_conjTranspose_mul_self _).smul ci
  · rw [← ans o x x0]; unfold Asking.share; simp

end OnThePage
end

#print axioms OnThePage.a_positive_table_is_a_square
#print axioms OnThePage.exactly
#print axioms OnThePage.negations
#print axioms OnThePage.sums
#print axioms OnThePage.rational_parts
#print axioms OnThePage.not_every_part
#print axioms OnThePage.enough
#print axioms OnThePage.all_four_as_near_as_one_likes
#print axioms OnThePage.chances_add
#print axioms OnThePage.the_question_does_not_matter
#print axioms OnThePage.how_often_adds
#print axioms OnThePage.every_answer_has_a_matrix
