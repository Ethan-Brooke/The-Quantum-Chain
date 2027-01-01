/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import WhateverIsDoneBetween

/-!
# Any number of successive answers, to arbitrary accuracy

**Theorem** (`as_near_as_you_like`). Let a proper course with a nonzero total contain any number of questions, with any
lossless operations between them. For every positive distance there is a finite list of courses. Every occupant of the
foundation that performs them again and again also performs the given course again and again, and the relative frequency
of each of its pages differs from the Born share by at most this distance.

By `no_finite_list_fixes_it` the distance cannot be replaced by zero in general.

**Proof.** The relative frequency at a strip is a function of its row, is not negative, and adds up over a complete system
(`TheRowsAddUp.lean`). It is zero for every row that annihilates the amplitudes of the page (`never`). Write the strip `c`
as the sum of its component along these amplitudes and a remainder `h`. Consider `K` strips with the component plus `h`, and
one strip with the component minus `K` times `h`. In the sum over these `K + 1` strips the mixed terms vanish, and the total
is `K + 1` times the value of the component. Each of the `K` strips therefore has at most `1 + 1/K` times this value
(`no_more_than`). Since the values add up, each is also bounded from below (`one_more_answer`).
-/

set_option autoImplicit false

open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks ids_several)
open Minimal.Stages.Own (Doing sums num G num_mul num_add num_zero num_sum num_nat num_star)
open Classical

variable {n m : ℕ}

section
variable {b : Course n} {k : ℕ} {Y : Finset ℕ}

theorem num_star_self (w : G) : num (star w) * num w = ((norm2 w : ℤ) : ℂ) := by
  rw [← num_mul, star_mul_sq]; simp [num]

/-- **An upper bound.** The relative frequency of one further answer is at most `1 + 1/K` times the Born value. -/
theorem no_more_than (o : Ok b k Y) {g : Fin n → G} (tg : ∀ a, tally (draw (act b)) Y a = (1 + I) * num (g a)) {A : ℕ} (A0 : 0 < A) (hA : ∑ a, norm2 (g a) = A)
    (c : Fin n) {K : ℕ} (K0 : 0 < K) : Sure fun O => hit O b k c Y ≤ (1 + 1 / K) * ((norm2 (g c) : ℝ) / A) * pageShare O b fun Z => Z = Y := by
  let u : Fin n → G := fun a => star (g a)
  have nu : ∀ a, norm2 (u a) = norm2 (g a) := fun a => by simp [u, norm2]
  have su : size u = A := by rw [← hA]; exact Finset.sum_congr rfl fun a _ => nu a
  have cA : ((size u : ℤ) : G) = A := by rw [su]; simp
  obtain ⟨C, hC⟩ : ∃ C : ℕ, norm2 (g c) = C := ⟨(norm2 (g c)).toNat, (Int.toNat_of_nonneg (norm2_nonneg _)).symm⟩
  have CA : C ≤ A := by
    have := Finset.single_le_sum (f := fun a => norm2 (g a)) (fun _ _ => norm2_nonneg _) (Finset.mem_univ c)
    rw [hA] at this; rw [hC] at this; exact_mod_cast this
  let μ := K + 1
  let M := μ * A
  have M0 : 0 < M := Nat.mul_pos (Nat.succ_pos K) A0
  have le : μ * C ≤ μ * μ * A := by
    calc μ * C ≤ μ * A := Nat.mul_le_mul_left _ CA
      _ = μ * 1 * A := by ring
      _ ≤ μ * μ * A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos K))
  have orth : ∀ s, ∑ a, num (over u s a) * tally (draw (act b)) Y a = 0 := fun s => by
    have e : ∀ a, num (over u s a) * tally (draw (act b)) Y a = (1 + I) * ((if a = s then (A : ℂ) * num (g a) else 0) - num (g s) * (num (star (g a)) * num (g a))) := fun a => by
      rw [tg]; simp only [over, u, star_star, cA, sub_eq_add_neg, num_add]
      have neg : num (-(g s * star (g a))) = -(num (g s) * num (star (g a))) := by
        rw [← num_mul]; simp [num]; ring
      rw [neg]
      by_cases h : a = s
      · rw [if_pos h, if_pos h, num_nat]; ring
      · rw [if_neg h, if_neg h, num_zero]; ring
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_congr rfl fun a _ => num_star_self (g a), ← Int.cast_sum, hA]
    simp; right; ring
  let ρ3 : Option (Fin n) → Fin n → G := fun i => i.elim u (over u)
  let w3 : Option (Fin n) → ℕ := fun i => i.elim (μ * μ * A) fun _ => μ * μ
  have f3 := val_frame o M0 ρ3 w3 (by
    rw [Fintype.sum_option]
    show ((μ * μ * A : ℕ) : G) • outer u + ∑ s, ((μ * μ : ℕ) : G) • outer (over u s) = _
    rw [← Finset.smul_sum, sum_over, cA]; simp only [M]; push_cast; module)
  let y : Fin n → G := fun a => g c * u a - K * over u c a
  let ρ4 : Option (Option (Option (Fin n))) → Fin n → G := fun i => i.elim (unit (A : G) c) fun i => i.elim y ρ3
  let w4 : Option (Option (Option (Fin n))) → ℕ := fun i => i.elim K fun i => i.elim 1 fun i => i.elim (μ * μ * A - μ * C) fun s => if s = c then μ else μ * μ
  have uc : unit (A : G) c = fun a => over u c a + g c * u a := by
    funext a; simp only [unit, over, u, star_star, cA]; ring
  have f4 := val_frame o M0 ρ4 w4 (by
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
    show (K : G) • outer (unit (A : G) c) + (((1 : ℕ) : G) • outer y + (((μ * μ * A - μ * C : ℕ) : G) • outer u + ∑ s, (w4 (some (some (some s))) : G) • outer (over u s))) = _
    have e1 : (K : G) • outer (unit (A : G) c) + outer y = ((μ : G) * C) • outer u + ((K : G) * μ) • outer (over u c) := by
      have hs : star (g c) * g c = (C : G) := by rw [star_mul_sq, hC]; simp
      rw [uc]; ext1 a a'
      simp only [Matrix.add_apply, Matrix.smul_apply, outer, smul_eq_mul, y, star_add, star_sub, star_mul', star_natCast, μ]
      push_cast; rw [← hs]; ring
    have e2 : ∑ s, (w4 (some (some (some s))) : G) • outer (over u s) = ((μ : G) * μ) • ∑ s, outer (over u s) - ((K : G) * μ) • outer (over u c) := by
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase (a := c) Finset.univ (fun s => ((μ : G) * μ) • outer (over u s)) (Finset.mem_univ c)]
      have h1 : (w4 (some (some (some c))) : G) = μ := by simp [w4]
      have h2 : ∑ x ∈ Finset.univ.erase c, (w4 (some (some (some x))) : G) • outer (over u x) = ∑ x ∈ Finset.univ.erase c, ((μ : G) * μ) • outer (over u x) :=
        Finset.sum_congr rfl fun x hx => by simp [w4, (Finset.mem_erase.1 hx).1]
      rw [h1, h2]; simp only [μ]; push_cast; module
    rw [Nat.cast_one, one_smul, ← add_assoc, e1, e2, sum_over, cA, Nat.cast_sub le]; simp only [M]; push_cast; module)
  have f5 := val_frame o M0 (unit (A : G)) (fun _ : Fin n => μ * μ) (by
    rw [sum_unit, norm2_nat, ← Matrix.smul_one_eq_diagonal]; simp only [M]; push_cast; module)
  let ρ6 : Option (Fin n) → Fin n → G := fun i => i.elim (unit (M : G) c) (unit (A : G))
  let w6 : Option (Fin n) → ℕ := fun i => i.elim 1 fun s => if s = c then 0 else μ * μ
  have f6 := val_frame o M0 ρ6 w6 (by
    rw [Fintype.sum_option]
    show ((1 : ℕ) : G) • outer (unit (M : G) c) + ∑ s, (w6 (some s) : G) • outer (unit (A : G) s) = _
    have e : ∀ s, (w6 (some s) : G) = (μ : G) * μ + if s = c then -((μ : G) * μ) else 0 := fun s => by
      by_cases h : s = c <;> simp [w6, h]
    rw [Finset.sum_congr rfl fun s _ => (by rw [e s] : _ = ((μ : G) * μ + if s = c then -((μ : G) * μ) else 0) • outer (unit (A : G) s)), sum_unit, diagonal_two, outer_unit, norm2_nat, norm2_nat]
    simp only [M]; push_cast; module)
  have z3 : ∀ s, Sure fun O => val O b k Y M (over u s) = 0 := fun s => by
    obtain ⟨m', V, s', hV⟩ := f3.1 (some s) (Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos K)).ne'
    exact ((val_is o M0 hV).and (never b o M0 hV (orth s))).mono fun O _ a => a.1.symm.trans a.2
  refine (((f3.2.and f4.2).and (f5.2.and f6.2)).and ((Sure.all z3).and (val_is o M0 (shows_itself b c M0)))).mono fun O _ a => ?_
  obtain ⟨⟨⟨a3, a4⟩, a5, a6⟩, az, a7⟩ := a
  set D := pageShare O b fun Z => Z = Y
  have A0' : (0 : ℝ) < A := by exact_mod_cast A0
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have μμ : (μ : ℝ) = K + 1 := by simp [μ]
  have μ0' : (0 : ℝ) < μ := by rw [μμ]; linarith
  rw [Fintype.sum_option] at a3 a6
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option] at a4
  have b3 : (μ : ℝ) * μ * A * val O b k Y M u = D := by
    have : ∑ s, (w3 (some s) : ℝ) * val O b k Y M (ρ3 (some s)) = 0 := Finset.sum_eq_zero fun s _ => by
      show _ * val O b k Y M (over u s) = 0; rw [az, mul_zero]
    rw [this, add_zero] at a3; rw [← a3]; simp [w3, ρ3]
  have b4 : (K : ℝ) * val O b k Y M (unit (A : G) c) + val O b k Y M y + ((μ : ℝ) * μ * A - μ * C) * val O b k Y M u = D := by
    have : ∑ s, (w4 (some (some (some s))) : ℝ) * val O b k Y M (ρ4 (some (some (some s)))) = 0 := Finset.sum_eq_zero fun s _ => by
      show _ * val O b k Y M (over u s) = 0; rw [az, mul_zero]
    rw [this, add_zero] at a4; rw [← a4]
    show _ = (K : ℝ) * val O b k Y M (unit (A : G) c) + (((1 : ℕ) : ℝ) * val O b k Y M y + ((μ * μ * A - μ * C : ℕ) : ℝ) * val O b k Y M u)
    rw [Nat.cast_sub le]; push_cast; ring
  have b5 : hit O b k c Y = (μ : ℝ) * μ * val O b k Y M (unit (A : G) c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at a5 a6
    have h2 : ∑ x ∈ Finset.univ.erase c, (w6 (some x) : ℝ) * val O b k Y M (ρ6 (some x)) = ∑ x ∈ Finset.univ.erase c, ((μ * μ : ℕ) : ℝ) * val O b k Y M (unit (A : G) x) :=
      Finset.sum_congr rfl fun x hx => by simp [w6, ρ6, (Finset.mem_erase.1 hx).1]
    have h3 : (w6 (some c) : ℝ) = 0 := by simp [w6]
    have h4 : (w6 none : ℝ) * val O b k Y M (ρ6 none) = val O b k Y M (unit (M : G) c) := by simp [w6, ρ6]
    rw [h2, h3, h4, zero_mul, zero_add] at a6
    push_cast at a5 a6
    rw [a7]; linarith
  have vy := val_nonneg O b k Y M y
  have vu : val O b k Y M u = D / (μ * μ * A) := by rw [← b3]; field_simp
  have up : (K : ℝ) * val O b k Y M (unit (A : G) c) ≤ μ * C * (D / (μ * μ * A)) := by rw [← vu]; nlinarith
  rw [b5, hC, Int.cast_natCast]
  have : val O b k Y M (unit (A : G) c) ≤ μ * C * (D / (μ * μ * A)) / K := by rw [le_div_iff₀ K0']; linarith
  calc (μ : ℝ) * μ * val O b k Y M (unit (A : G) c) ≤ μ * μ * (μ * C * (D / (μ * μ * A)) / K) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = (1 + 1 / K) * (C / A) * D := by rw [μμ]; field_simp

/-- **One further answer.** Its relative frequency together with the page `Y` is the relative frequency of `Y` times
the Born share of the strip, up to `1/K`. -/
theorem one_more_answer (o : Ok b k Y) {g : Fin n → G} (tg : ∀ a, tally (draw (act b)) Y a = (1 + I) * num (g a)) {A : ℕ} (A0 : 0 < A) (hA : ∑ a, norm2 (g a) = A)
    (c : Fin n) {K : ℕ} (K0 : 0 < K) : Sure fun O => |hit O b k c Y - (norm2 (g c) : ℝ) / A * pageShare O b fun Z => Z = Y| ≤ 1 / K := by
  refine ((Sure.all fun c => no_more_than o tg A0 hA c K0).and (hit_add o)).mono fun O _ a => ?_
  obtain ⟨up, sum⟩ := a
  have D0 : 0 ≤ pageShare O b fun Z => Z = Y := pageShare_nonneg _ _
  have D1 : (pageShare O b fun Z => Z = Y) ≤ 1 := pageShare_le_one _ _
  generalize (pageShare O b fun Z => Z = Y) = D at *
  have A0' : (0 : ℝ) < A := by exact_mod_cast A0
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  let q : Fin n → ℝ := fun c => (norm2 (g c) : ℝ) / A
  have q0 : ∀ c, 0 ≤ q c := fun c => div_nonneg (by exact_mod_cast norm2_nonneg (g c)) A0'.le
  have qs : ∑ c, q c = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq A0'.ne']; exact_mod_cast hA
  have small : ∀ c, q c * D ≤ D := fun c => by
    have : q c ≤ 1 := by rw [← qs]; exact Finset.single_le_sum (fun c _ => q0 c) (Finset.mem_univ c)
    exact mul_le_of_le_one_left D0 this
  have dk : D / K ≤ 1 / K := div_le_div_of_nonneg_right D1 K0'.le
  have up' : ∀ c, hit O b k c Y ≤ q c * D + q c * D / K := fun c => (up c).trans (le_of_eq (by show (1 + 1 / (K : ℝ)) * q c * D = _; ring))
  have u1 := up' c
  have l1 : ∑ s ∈ Finset.univ.erase c, hit O b k s Y ≤ ∑ s ∈ Finset.univ.erase c, (q s * D + q s * D / K) := Finset.sum_le_sum fun s _ => up' s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at sum qs
  have l2 : ∑ s ∈ Finset.univ.erase c, (q s * D + q s * D / K) = (1 - q c) * D + (1 - q c) * D / K := by
    have : ∑ s ∈ Finset.univ.erase c, q s = 1 - q c := by linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, this]
  have l3 : (1 - q c) * D / K ≤ D / K := div_le_div_of_nonneg_right (by nlinarith [q0 c]) K0'.le
  have l4 : q c * D / K ≤ D / K := div_le_div_of_nonneg_right (small c) K0'.le
  show |hit O b k c Y - q c * D| ≤ 1 / K
  rw [abs_le]
  constructor
  · rw [l2] at l1; linarith
  · linarith
end

/-- The Born share of the page `Y`: its amount divided by the total. -/
noncomputable def squareShare (p : Course n) (Y : Finset ℕ) : ℝ := amount (draw (act p)) Y / total (act p)

theorem near : ∀ {n : ℕ} (p : Course n), Proper p → Left p → ∀ ε : ℝ, 0 < ε →
    Sure fun O => ∀ Y : (ids (act p)).powerset, |(pageShare O p fun Z => Z = Y) - squareShare p Y| ≤ ε := by
  have fresh : ∀ {n : ℕ} (p : Course n), (ids (act p)).sup id + 1 ∉ ids (act p) := fun p h => by
    have : (ids (act p)).sup id + 1 ≤ (ids (act p)).sup id := Finset.le_sup (f := id) h
    omega
  intro n p
  induction p with
  | @run n M =>
    intro pp l ε ε0
    refine (sure_again pp l).mono fun O W a Y => ?_
    have Y0 : (Y : Finset ℕ) = ∅ := Finset.subset_empty.1 (Finset.mem_powerset.1 Y.2)
    have s1 : (pageShare O (.run M) fun Z => Z = ∅) = 1 := by
      have := O.finite
      obtain ⟨t, -, ht⟩ := a 0
      have : Nonempty {x // O.Does (.run M) x} := ⟨⟨_, ht⟩⟩
      rw [pageShare_congr (Q' := fun _ => True) fun x d => ⟨fun _ => trivial, fun _ => Finset.subset_empty.1 (page_in W pp d)⟩, pageShare]
      simp only [and_true]
      exact div_self (by exact_mod_cast (Nat.card_pos (α := {x // O.Does (.run M) x})).ne')
    have s2 : squareShare (.run M) ∅ = 1 := by
      have e : total (act (Course.run M)) = amount (draw (act (Course.run M))) ∅ := by
        show ∑ Y ∈ (∅ : Finset ℕ).powerset, _ = _; simp
      rw [squareShare, e]; exact div_self (by rw [← e]; exact l)
    rw [Y0, s1, s2]; simpa using ε0.le
  | @ways n p S ih =>
    intro pp l ε ε0
    have l' := (left_ways pp).1 l
    obtain ⟨N, N0, e⟩ := amount_several pp.2.1 pp.2.2
    have i : ids (act (p.ways S)) = ids (act p) := ids_ways _ pp.2.1
    have N0' : (N : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
    have sq : ∀ Y, squareShare (p.ways S) Y = squareShare p Y := fun Y => by
      have t : total (act (p.ways S)) = N * total (act p) := by
        show ∑ Y ∈ (ids (several (act p) S)).powerset, amount (draw (several (act p) S)) Y = _
        rw [ids_several S pp.2.1, total, Finset.mul_sum]; exact Finset.sum_congr rfl fun Y _ => e _ _
      rw [squareShare, t, show amount (draw (act (p.ways S))) Y = N * amount (draw (act p)) Y from e _ _, mul_div_mul_left _ _ N0', squareShare]
    refine ((ih pp.1 l' ε ε0).and (Sure.all fun Y : (ids (act p)).powerset => (Done.now.ways S pp.2.1 pp.2.2).share (b := p) (k := (ids (act p)).sup id + 1) (Y := Y)
      ⟨pp.1, l', fresh p, Finset.mem_powerset.1 Y.2⟩)).mono fun O _ a Y => ?_
    have a1 := a.1 ⟨Y, by rw [← i]; exact Y.2⟩
    rw [sq, a.2 ⟨Y, by rw [← i]; exact Y.2⟩]; exact a1
  | @room n p r ih =>
    intro pp l ε ε0
    have l' := left_room.1 l
    refine ((ih pp l' ε ε0).and (Sure.all fun Y : (ids (act p)).powerset => page_room (k := (ids (act p)).sup id + 1) (Y := Y)
      (X := p) ⟨pp, l', fresh p, Finset.mem_powerset.1 Y.2⟩ r)).mono fun O _ a Y => ?_
    have sq : squareShare (p.room r) Y = squareShare p Y := by rw [squareShare, squareShare]; show amount (draw ((act p).room r)) Y / total ((act p).room r) = _; rw [amount_room, total_room]
    rw [sq, a.2 Y]; exact a.1 Y
  | @ask n p j c ih =>
    intro pp l ε ε0
    have l' := (left_ask pp).1 l
    have T0 : 0 < total (act p) := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => amount_nonneg _ _) (Ne.symm l')
    have hj : j ∉ ids (act p) := pp.2
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε / 4))
    have K0 : 0 < K := by
      have : (0 : ℝ) < K := lt_trans (by positivity) hK
      exact_mod_cast this
    have hK' : 1 / (K : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ (by exact_mod_cast K0)]; rw [div_lt_iff₀ (by positivity)] at hK; linarith
    have half : ε / 4 > 0 := by positivity
    -- the answer yes, for each earlier page
    have yes : ∀ Y : (ids (act p)).powerset, Sure fun O => |hit O p j c Y - squareShare (p.ask j c) (insert j (Y : Finset ℕ))| ≤ ε / 2 := fun Y => by
      have o : Ok p j (Y : Finset ℕ) := ⟨pp.1, l', hj, Finset.mem_powerset.1 Y.2⟩
      have jY : j ∉ (Y : Finset ℕ) := o.fresh
      let g : Fin n → G := left_over (draw (act p)) Y
      have tg : ∀ a, tally (draw (act p)) Y a = (1 + I) * num (g a) := left_over_is _ _
      have nt : ∀ a, ‖tally (draw (act p)) Y a‖ ^ 2 = 2 * norm2 (g a) := fun a => by
        rw [tg, Complex.sq_norm, Complex.normSq_mul, show Complex.normSq (num (g a)) = norm2 (g a) from Minimal.Stages.Own.normSq_num _]
        congr 1; simp [Complex.normSq_apply]; norm_num
      obtain ⟨A, hA⟩ : ∃ A : ℕ, ∑ a, norm2 (g a) = A := ⟨(∑ a, norm2 (g a)).toNat, (Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => norm2_nonneg _)).symm⟩
      have am : amount (draw (act p)) Y = 2 * A := by
        have : (∑ a, (norm2 (g a) : ℝ)) = A := by exact_mod_cast hA
        rw [amount, Finset.sum_congr rfl fun a _ => nt a, ← Finset.mul_sum, this]
      have sq : squareShare (p.ask j c) (insert j (Y : Finset ℕ)) = 2 * norm2 (g c) / total (act p) := by
        rw [squareShare]; show amount (draw ((act p).ask j c)) _ / total ((act p).ask j c) = _
        rw [(amount_ask (act p) c hj jY).1, total_ask _ _ hj, nt]
      have gc0 : (0 : ℝ) ≤ norm2 (g c) := by exact_mod_cast norm2_nonneg (g c)
      by_cases A0 : A = 0
      · have gc : norm2 (g c) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm2_nonneg _).1 (by rw [hA, A0]; rfl) c (Finset.mem_univ c)
        refine ((ih pp.1 l' (ε / 4) half).and (hit_add o)).mono fun O _ a => ?_
        have h1 := a.1 Y
        rw [squareShare, am, A0] at h1
        have h2 : hit O p j c Y ≤ pageShare O p fun Z => Z = Y := by rw [← a.2]; exact Finset.single_le_sum (fun c _ => hit_nonneg O p j c Y) (Finset.mem_univ c)
        rw [sq, gc]
        have h3 := hit_nonneg O p j c Y
        rw [abs_le] at h1 ⊢
        simp at h1 ⊢
        constructor <;> linarith [h1.1, h1.2]
      · have A0' : 0 < A := Nat.pos_of_ne_zero A0
        have AR : (0 : ℝ) < A := by exact_mod_cast A0'
        refine ((ih pp.1 l' (ε / 4) half).and (one_more_answer o tg A0' hA c K0)).mono fun O _ a => ?_
        have h1 := a.1 Y
        have h2 := a.2
        rw [squareShare, am] at h1
        have q1 : (norm2 (g c) : ℝ) / A ≤ 1 := by
          rw [div_le_one AR]
          have := Finset.single_le_sum (f := fun a => norm2 (g a)) (fun _ _ => norm2_nonneg _) (Finset.mem_univ c)
          rw [hA] at this; exact_mod_cast this
        have q0 : 0 ≤ (norm2 (g c) : ℝ) / A := div_nonneg gc0 AR.le
        have e : squareShare (p.ask j c) (insert j (Y : Finset ℕ)) = (norm2 (g c) : ℝ) / A * (2 * A / total (act p)) := by rw [sq]; field_simp
        have h3 : |(norm2 (g c) : ℝ) / A * (pageShare O p fun Z => Z = Y) - (norm2 (g c) : ℝ) / A * (2 * A / total (act p))| ≤ ε / 4 := by
          rw [← mul_sub, abs_mul, abs_of_nonneg q0]
          exact (mul_le_of_le_one_left (abs_nonneg _) q1).trans h1
        rw [e]
        have := abs_sub_le (hit O p j c Y) ((norm2 (g c) : ℝ) / A * pageShare O p fun Z => Z = Y) ((norm2 (g c) : ℝ) / A * (2 * A / total (act p)))
        linarith
    refine ((Sure.all yes).and ((ih pp.1 l' (ε / 4) half).and (sure_before (.ask j c .now) pp l'))).mono fun O W a Y => ?_
    obtain ⟨a1, a2, a3⟩ := a
    have Yin : (Y : Finset ℕ) ⊆ insert j (ids (act p)) := Finset.mem_powerset.1 Y.2
    by_cases q : j ∈ (Y : Finset ℕ)
    · have Y0 : (Y : Finset ℕ).erase j ∈ (ids (act p)).powerset := Finset.mem_powerset.2 fun y hy => (Finset.mem_insert.1 (Yin (Finset.mem_of_mem_erase hy))).resolve_left (Finset.ne_of_mem_erase hy)
      have := a1 ⟨_, Y0⟩
      simp only [hit, Finset.insert_erase q] at this
      linarith
    · have Yp : (Y : Finset ℕ) ∈ (ids (act p)).powerset := Finset.mem_powerset.2 fun y hy => (Finset.mem_insert.1 (Yin hy)).resolve_left fun e => q (e ▸ hy)
      have h1 := a1 ⟨_, Yp⟩
      have h2 := a2 ⟨_, Yp⟩
      have h3 := a3 fun Z => Z = Y
      have split : (pageShare O (p.ask j c) fun Z => Z = Y) + hit O p j c Y = pageShare O p fun Z => Z = Y := by
        rw [← h3]
        have := pageShare_sum (O := O) (p.ask j c) (fun Z => Z ∩ ids (act p) = Y) (fun (i : Bool) (Z : Finset ℕ) => if i then Z = insert j (Y : Finset ℕ) else Z = Y) (fun x d => ?_) fun x d i i' => ?_
        · rw [Fintype.sum_bool] at this
          simp only [if_true, Bool.false_eq_true, if_false] at this
          rw [add_comm]; exact this
        · have px : O.page x ⊆ insert j (ids (act p)) := page_in W pp d
          constructor
          · intro e
            by_cases hx : j ∈ O.page x
            · refine ⟨true, ?_⟩
              show O.page x = insert j (Y : Finset ℕ)
              rw [← e]; ext y; simp only [Finset.mem_insert, Finset.mem_inter]
              constructor
              · intro hy; exact (Finset.mem_insert.1 (px hy)).imp id fun h => ⟨hy, h⟩
              · rintro (rfl | h)
                · exact hx
                · exact h.1
            · refine ⟨false, ?_⟩
              show O.page x = Y
              rw [← e]; symm; refine Finset.inter_eq_left.2 fun y hy => (Finset.mem_insert.1 (px hy)).resolve_left fun h => hx (h ▸ hy)
          · rintro ⟨i, h⟩
            cases i
            · have h : O.page x = Y := h
              rw [h]; exact Finset.inter_eq_left.2 (Finset.mem_powerset.1 Yp)
            · have h : O.page x = insert j (Y : Finset ℕ) := h
              rw [h, Finset.insert_inter_of_notMem hj]; exact Finset.inter_eq_left.2 (Finset.mem_powerset.1 Yp)
        · cases i <;> cases i' <;> simp only [if_true, Bool.false_eq_true, if_false]
          · intros; trivial
          · intro h h'; exact absurd (h ▸ h' ▸ Finset.mem_insert_self j _) q
          · intro h h'; exact absurd (h' ▸ h ▸ Finset.mem_insert_self j _) q
          · intros; trivial
      have sq : squareShare (p.ask j c) Y + squareShare (p.ask j c) (insert j (Y : Finset ℕ)) = squareShare p Y := by
        simp only [squareShare]
        show amount (draw ((act p).ask j c)) _ / total ((act p).ask j c) + amount (draw ((act p).ask j c)) _ / total ((act p).ask j c) = _
        rw [total_ask _ _ hj, ← add_div, (amount_ask (act p) c hj q).2]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Any number of successive answers, to arbitrary accuracy.** -/
theorem as_near_as_you_like (p : Course n) (pp : Proper p) (l : Left p) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ q ∈ L, O.Again q.2) → O.Again p ∧
      ∀ Y ∈ (ids (act p)).powerset, ∃ r : ℝ, PageIs O p (fun Z => Z = Y) r ∧ |r - amount (draw (act p)) Y / total (act p)| ≤ ε :=
  ((sure_again pp l).and (near p pp l ε ε0)).mono fun _ W a => ⟨a.1, fun Y hY => ⟨_, pageShare_is W p _ a.1, a.2 ⟨Y, hY⟩⟩⟩

/-! ## Example: two answers with a half-silvered mirror between them -/

/-- In the course `asked_twice` both answers are yes with frequency one fourth, to arbitrary accuracy. -/
theorem asked_twice_is_near (ε : ℝ) (ε0 : 0 < ε) : ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ q ∈ L, O.Again q.2) → O.Again asked_twice ∧
    ∃ r : ℝ, PageIs O asked_twice (fun Z => Z = {1, 0}) r ∧ |r - 1 / 4| ≤ ε := by
  obtain ⟨a, t, -⟩ := asked_twice_counts
  obtain ⟨L, f, h⟩ := as_near_as_you_like asked_twice asked_twice_proper (by show total _ ≠ 0; rw [t]; norm_num) ε ε0
  refine ⟨L, f, fun O W A => ⟨(h O W A).1, ?_⟩⟩
  obtain ⟨r, hr, e⟩ := (h O W A).2 {1, 0} (by rw [asked_twice_ids]; exact Finset.mem_powerset_self _)
  refine ⟨r, hr, ?_⟩
  rw [a, t] at e; norm_num at e ⊢; exact e

/-! ## Example: three answers with the multiplier 3 between them -/

/-- An operation with the multiplier 3. The fraction `1 + i`, or `1 - i`, of a strip remains, and the fraction of
modulus one passes to the other. -/
def thirds : CoherentSum 2 := [[], [.step 0, .step 1, .step 1, .step 1], [.swap 0 1, .step 1, .step 1]]
theorem thirds_whole : thirds.matrixᴴ * thirds.matrix = (3 : ℂ) • 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [thirds, CoherentSum.matrix, Paper50.matrix, Move.matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.one_apply, Equiv.swap_apply_def] <;>
    ring_nf <;> norm_num [Complex.I_sq]
theorem thirds_lossless : thirds.NoLoss := ⟨3, by decide, by simpa using thirds_whole⟩

/-- Two ways; a question at the first strip; the operation; the same question; the operation; and the same question.
-/
def asked_three_times : Course 2 := (((((Course.run twoWays).ask 0 0).ways thirds).ask 1 0).ways thirds).ask 2 0

theorem asked_three_times_ids : ids (act asked_three_times) = {2, 1, 0} := by decide
theorem asked_three_times_proper : Proper asked_three_times := by
  have i1 : ids (act ((Course.run twoWays).ask 0 0)) = {0} := by decide
  have i2 : ids (act ((((Course.run twoWays).ask 0 0).ways thirds).ask 1 0)) = {1, 0} := by decide
  refine ⟨⟨⟨⟨⟨trivial, by decide⟩, by simp [thirds], thirds_lossless⟩, ?_⟩, by simp [thirds], thirds_lossless⟩, ?_⟩
  · show 1 ∉ ids (act (((Course.run twoWays).ask 0 0).ways thirds)); rw [ids_ways _ (by simp [thirds]), i1]; decide
  · show 2 ∉ ids (act ((((Course.run twoWays).ask 0 0).ways thirds).ask 1 0 |>.ways thirds)); rw [ids_ways _ (by simp [thirds]), i2]; decide

/-- The amount of a page as an integer. -/
theorem amount_counted (r : Row n) (Y : Finset ℕ) : amount r Y = ((2 * ∑ c, norm2 (left_over r Y c) : ℤ) : ℝ) := by
  have nt : ∀ a, ‖tally r Y a‖ ^ 2 = 2 * (norm2 (left_over r Y a) : ℝ) := fun a => by
    rw [left_over_is, Complex.sq_norm, Complex.normSq_mul, show Complex.normSq (num (left_over r Y a)) = norm2 (left_over r Y a) from Minimal.Stages.Own.normSq_num _]
    congr 1; simp [Complex.normSq_apply]; norm_num
  rw [amount, Finset.sum_congr rfl fun a _ => nt a, ← Finset.mul_sum]; push_cast; rfl

/-- The eighteen ways of this course. -/
def eighteen : Row 2 :=
  [⟨{2, 1, 0}, 0, (true, true)⟩, ⟨∅, 1, (false, true)⟩, ⟨{2, 1, 0}, 0, (false, true)⟩, ⟨∅, 1, (true, true)⟩, ⟨{0}, 1, (false, false)⟩, ⟨{2, 1}, 0, (false, true)⟩,
    ⟨{2, 1, 0}, 0, (false, true)⟩, ⟨∅, 1, (true, true)⟩, ⟨{2, 1, 0}, 0, (false, false)⟩, ⟨∅, 1, (true, false)⟩, ⟨{0}, 1, (false, true)⟩, ⟨{2, 1}, 0, (false, false)⟩,
    ⟨{1, 0}, 1, (false, false)⟩, ⟨{2}, 0, (false, true)⟩, ⟨{1, 0}, 1, (true, false)⟩, ⟨{2}, 0, (true, true)⟩, ⟨{2, 0}, 0, (false, false)⟩, ⟨{1}, 1, (true, false)⟩]
theorem asked_three_times_drawn : draw (act asked_three_times) = eighteen := by decide

theorem eighteen_left : 2 * ∑ c, norm2 (left_over eighteen {2, 1, 0} c) = 8 ∧ 2 * ∑ c, norm2 (left_over eighteen ∅ c) = 8 ∧ 2 * ∑ c, norm2 (left_over eighteen {0} c) = 4 ∧
    2 * ∑ c, norm2 (left_over eighteen {1} c) = 2 ∧ 2 * ∑ c, norm2 (left_over eighteen {2} c) = 4 ∧ 2 * ∑ c, norm2 (left_over eighteen {1, 0} c) = 4 ∧
    2 * ∑ c, norm2 (left_over eighteen {2, 0} c) = 2 ∧ 2 * ∑ c, norm2 (left_over eighteen {2, 1} c) = 4 := by decide

theorem asked_three_times_counts : amount (draw (act asked_three_times)) {2, 1, 0} = 8 ∧ total (act asked_three_times) = 36 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := eighteen_left
  have pw : ({2, 1, 0} : Finset ℕ).powerset = {∅, {0}, {1}, {2}, {1, 0}, {2, 0}, {2, 1}, {2, 1, 0}} := by decide
  refine ⟨by rw [amount_counted, asked_three_times_drawn, e1]; norm_num, ?_⟩
  rw [total, asked_three_times_ids, pw, asked_three_times_drawn, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [amount_counted, e1, e2, e3, e4, e5, e6, e7, e8]; norm_num

/-- **Three successive answers.** All three are yes with frequency two ninths, to arbitrary accuracy. The multiplier 3
is not the squared modulus of a Gaussian integer. -/
theorem asked_three_times_is_near (ε : ℝ) (ε0 : 0 < ε) : ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ q ∈ L, O.Again q.2) → O.Again asked_three_times ∧
    ∃ r : ℝ, PageIs O asked_three_times (fun Z => Z = {2, 1, 0}) r ∧ |r - 2 / 9| ≤ ε := by
  obtain ⟨a, t⟩ := asked_three_times_counts
  obtain ⟨L, f, h⟩ := as_near_as_you_like asked_three_times asked_three_times_proper (by show total _ ≠ 0; rw [t]; norm_num) ε ε0
  refine ⟨L, f, fun O W A => ⟨(h O W A).1, ?_⟩⟩
  obtain ⟨r, hr, e⟩ := (h O W A).2 {2, 1, 0} (by rw [asked_three_times_ids]; exact Finset.mem_powerset_self _)
  refine ⟨r, hr, ?_⟩
  rw [a, t] at e; norm_num at e ⊢; exact e

end Paper50.InMarks

open Paper50.InMarks in
#print axioms as_near_as_you_like
open Paper50.InMarks in
#print axioms asked_twice_is_near
open Paper50.InMarks in
#print axioms asked_three_times_is_near
