/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperRest
import Mathlib.NumberTheory.SumFourSquares

/-!
**What accuracy takes, first part: the table that is left over.**
A table `H` of whole Gaussian numbers that equals its own mirror, with a diagonal that outweighs the rest of each row, is a sum of `4 n²` tables of one row. Each whole number is a sum of four squares.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
local notation "𝔾" => GaussianInt
variable {n : ℕ}

/-- four squares for the size of a whole number -/
theorem four (q : ℤ) : ∃ f : Fin 4 → ℤ, ∑ k, f k * f k = |q| := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares q.natAbs
  refine ⟨![a, b, c, d], ?_⟩
  rw [Int.abs_eq_natAbs, ← h]; simp [Fin.sum_univ_four]; ring

/-- the row for the pair `a`, `b`: `l` at `a`, and `l` times `w` at `b` -/
def twoAt (a b : Fin n) (l w : 𝔾) : Fin n → 𝔾 := Pi.single a l + Pi.single b (l * w)

theorem twoAt_sum (a b : Fin n) (ab : a ≠ b) (q : ℤ) (c w : 𝔾) (hc : ((|q| : ℤ) : 𝔾) * w = c) (hw : ((|q| : ℤ) : 𝔾) * (star w * w) = ((|q| : ℤ) : 𝔾)) (f : Fin 4 → ℤ) (hf : ∑ k, f k * f k = |q|) (x y : Fin n) :
    ∑ k, star (twoAt a b (f k : 𝔾) w x) * twoAt a b (f k : 𝔾) w y =
      ((|q| : ℤ) : 𝔾) * ((if x = a then 1 else 0) * (if y = a then 1 else 0) + (if x = b then 1 else 0) * (if y = b then 1 else 0)) + c * ((if x = a then 1 else 0) * (if y = b then 1 else 0)) + star c * ((if x = b then 1 else 0) * (if y = a then 1 else 0)) := by
  have sq : (∑ k, (f k : 𝔾) * (f k : 𝔾)) = ((|q| : ℤ) : 𝔾) := by rw [← hf]; push_cast; rfl
  have st : ∀ z : ℤ, star (z : 𝔾) = (z : 𝔾) := fun z => by ext <;> simp
  have e : ∀ k, star (twoAt a b (f k : 𝔾) w x) * twoAt a b (f k : 𝔾) w y = ((f k : 𝔾) * (f k : 𝔾)) * (((if x = a then 1 else 0) + (if x = b then 1 else 0) * star w) * ((if y = a then 1 else 0) + (if y = b then 1 else 0) * w)) := fun k => by
    simp only [twoAt, Pi.add_apply, Pi.single_apply, star_add]
    split_ifs <;> simp only [star_mul', st, star_zero] <;> ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_mul, sq]
  have sc : ((|q| : ℤ) : 𝔾) * star w = star c := by rw [← hc, star_mul', st]
  linear_combination ((if x = a then (1 : 𝔾) else 0) * (if y = b then 1 else 0)) * hc + ((if x = b then (1 : 𝔾) else 0) * (if y = a then 1 else 0)) * sc + ((if x = b then (1 : 𝔾) else 0) * (if y = b then 1 else 0)) * hw

/-- the sign of a whole number -/
theorem with_sign (q : ℤ) (u : 𝔾) (hu : star u * u = 1) : ∃ w : 𝔾, ((|q| : ℤ) : 𝔾) * w = (q : 𝔾) * u ∧ ((|q| : ℤ) : 𝔾) * (star w * w) = ((|q| : ℤ) : 𝔾) := by
  rcases le_total 0 q with h | h
  · exact ⟨u, by rw [abs_of_nonneg h], by rw [hu, mul_one]⟩
  · exact ⟨-u, by rw [abs_of_nonpos h]; push_cast; ring, by rw [star_neg, neg_mul_neg, hu, mul_one]⟩

/-- **The table that is left over is `4 n²` tables of one row** -/
theorem in_rows (H : Matrix (Fin n) (Fin n) 𝔾) (mirror : ∀ a b, H b a = star (H a b)) (heavy : ∀ a, ∑ b ∈ Finset.univ.erase a, (|(H a b).re| + |(H a b).im|) ≤ (H a a).re) :
    ∃ L : Fin n × Fin n × Fin 4 → Fin n → 𝔾, ∀ x y, ∑ j, star (L j x) * L j y = H x y := by
  classical
  choose f hf using four
  have u1 : star (1 : 𝔾) * 1 = 1 := by decide
  have ui : star (⟨0, 1⟩ : 𝔾) * ⟨0, 1⟩ = 1 := by decide
  choose s hs hs' using fun q => with_sign q 1 u1
  choose t ht ht' using fun q => with_sign q ⟨0, 1⟩ ui
  let d : Fin n → ℤ := fun a => (H a a).re - ∑ b ∈ Finset.univ.erase a, (|(H a b).re| + |(H a b).im|)
  have d0 : ∀ a, |d a| = d a := fun a => abs_of_nonneg (by have := heavy a; simp only [d]; linarith)
  let L : Fin n × Fin n × Fin 4 → Fin n → 𝔾 := fun j =>
    if j.1 = j.2.1 then Pi.single j.1 (f (d j.1) j.2.2 : 𝔾) else if j.1 < j.2.1 then twoAt j.1 j.2.1 (f (H j.1 j.2.1).re j.2.2 : 𝔾) (s (H j.1 j.2.1).re) else twoAt j.2.1 j.1 (f (H j.2.1 j.1).im j.2.2 : 𝔾) (t (H j.2.1 j.1).im)
  refine ⟨L, fun x y => ?_⟩
  let δ : Fin n → Fin n → 𝔾 := fun x a => if x = a then 1 else 0
  -- what each pair gives
  let P : Fin n → Fin n → 𝔾 := fun a b => ((|(H a b).re| + |(H a b).im| : ℤ) : 𝔾) * (δ x a * δ y a + δ x b * δ y b) + H a b * (δ x a * δ y b) + star (H a b) * (δ x b * δ y a)
  have pair : ∀ a b, a < b → (∑ k, star (L (a, b, k) x) * L (a, b, k) y) + (∑ k, star (L (b, a, k) x) * L (b, a, k) y) = P a b := fun a b ab => by
    have e1 : ∀ k, L (a, b, k) = twoAt a b (f (H a b).re k : 𝔾) (s (H a b).re) := fun k => by simp only [L]; rw [if_neg ab.ne, if_pos ab]
    have e2 : ∀ k, L (b, a, k) = twoAt a b (f (H a b).im k : 𝔾) (t (H a b).im) := fun k => by simp only [L]; rw [if_neg ab.ne', if_neg (_root_.not_lt.2 ab.le)]
    simp only [e1, e2]
    rw [twoAt_sum a b ab.ne _ _ _ (hs _) (hs' _) _ (hf _), twoAt_sum a b ab.ne _ _ _ (ht _) (ht' _) _ (hf _)]
    have h : H a b = ((H a b).re : 𝔾) * 1 + ((H a b).im : 𝔾) * ⟨0, 1⟩ := by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    have h' : star (H a b) = star (((H a b).re : 𝔾) * 1) + star (((H a b).im : 𝔾) * ⟨0, 1⟩) := by rw [← star_add, ← h]
    simp only [P, δ]; rw [h']; conv_rhs => rw [show H a b * ((if x = a then (1 : 𝔾) else 0) * (if y = b then 1 else 0)) = (((H a b).re : 𝔾) * 1 + ((H a b).im : 𝔾) * ⟨0, 1⟩) * ((if x = a then (1 : 𝔾) else 0) * (if y = b then 1 else 0)) by rw [← h]]
    push_cast; ring
  have one : ∀ a, (∑ k, star (L (a, a, k) x) * L (a, a, k) y) = (d a : 𝔾) * (δ x a * δ y a) := fun a => by
    have st : ∀ z : ℤ, star (z : 𝔾) = (z : 𝔾) := fun z => by ext <;> simp
    have e : ∀ k, star (L (a, a, k) x) * L (a, a, k) y = ((f (d a) k : 𝔾) * (f (d a) k : 𝔾)) * (δ x a * δ y a) := fun k => by
      simp only [L, if_true, Pi.single_apply, δ]; split_ifs <;> simp [st]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_mul]; congr 1
    have h := hf (d a); rw [d0] at h
    have h' := congrArg (fun z : ℤ => (z : 𝔾)) h; push_cast at h'; exact h'
  have split : ∑ j, star (L j x) * L j y = (∑ a, (d a : 𝔾) * (δ x a * δ y a)) + ∑ a, ∑ b, if a < b then P a b else 0 := by
    let g : Fin n → Fin n → 𝔾 := fun a b => ∑ k, star (L (a, b, k) x) * L (a, b, k) y
    have s1 : ∑ j, star (L j x) * L j y = ∑ a, ∑ b, g a b := by rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
    have s2 : ∀ a b, g a b = (if a = b then g a a else 0) + (if a < b then g a b else 0) + (if b < a then g a b else 0) := fun a b => by
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne, h.le, _root_.not_lt.2 h.le]
      · subst h; simp
      · simp [h, h.ne', _root_.not_lt.2 h.le]
    have s3 : (∑ a, ∑ b, if b < a then g a b else 0) = ∑ a, ∑ b, if a < b then g b a else 0 := Finset.sum_comm
    rw [s1, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => s2 a b]
    simp only [Finset.sum_add_distrib]
    rw [s3, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq]; simp [g, one]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a < b
      · simp only [if_pos h]; exact pair a b h
      · simp only [if_neg h, add_zero]
  rw [split]
  have dsum : ∑ a, (d a : 𝔾) * (δ x a * δ y a) = if x = y then (d x : 𝔾) else 0 := by
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [δ, Ne.symm ha]) (by simp)]
    by_cases h : x = y
    · subst h; simp [δ]
    · simp [δ, h, Ne.symm h]
  rw [dsum]
  by_cases xy : x = y
  · subst xy
    rw [if_pos rfl]
    have im0 : (H x x).im = 0 := by have := congrArg Zsqrtd.im (mirror x x); simp at this; omega
    have w : ∀ a b, (|(H a b).re| + |(H a b).im|) = |(H b a).re| + |(H b a).im| := fun a b => by rw [mirror a b]; simp
    have off : (∑ a, ∑ b, if a < b then P a b else 0) = ((∑ b ∈ Finset.univ.erase x, (|(H x b).re| + |(H x b).im|) : ℤ) : 𝔾) := by
      have p : ∀ a b, (if a < b then P a b else 0) = (if a = x then (if x < b then ((|(H x b).re| + |(H x b).im| : ℤ) : 𝔾) else 0) else 0) + (if b = x then (if a < x then ((|(H x a).re| + |(H x a).im| : ℤ) : 𝔾) else 0) else 0) := fun a b => by
        by_cases h : a < b
        · by_cases ax : a = x
          · subst ax; simp [P, δ, h, h.ne, h.ne']
          · by_cases bx : b = x
            · subst bx; have h' := congrArg (fun z : ℤ => (z : 𝔾)) (w a b); push_cast at h'; simp [P, δ, h, h.ne, h.ne', h']
            · simp [P, δ, h, ax, bx, Ne.symm ax, Ne.symm bx]
        · by_cases ax : a = x
          · subst ax
            by_cases bx : b = a
            · subst bx; simp
            · simp [h, bx]
          · by_cases bx : b = x
            · subst bx; simp [h, ax]
            · simp [h, ax, bx]
      have a1 : (∑ a, ∑ b, if a = x then (if x < b then ((|(H x b).re| + |(H x b).im| : ℤ) : 𝔾) else 0) else 0) = ∑ b, if x < b then ((|(H x b).re| + |(H x b).im| : ℤ) : 𝔾) else 0 := by
        rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]; simp
      have a2 : (∑ a, ∑ b, if b = x then (if a < x then ((|(H x a).re| + |(H x a).im| : ℤ) : 𝔾) else 0) else 0) = ∑ a, if a < x then ((|(H x a).re| + |(H x a).im| : ℤ) : 𝔾) else 0 :=
        Finset.sum_congr rfl fun a _ => by simp
      rw [Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun b _ => p a b).trans Finset.sum_add_distrib, Finset.sum_add_distrib, a1, a2, ← Finset.sum_add_distrib, Int.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [lt_irrefl, if_false, add_zero, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with h | h
      · simp [h, _root_.not_lt.2 h.le]
      · simp [h, _root_.not_lt.2 h.le]
    rw [off]; simp only [d]
    ext
    · simp
    · simp [im0]
  · rw [if_neg xy, zero_add]
    have only : ∀ (a₀ b₀ : Fin n), a₀ < b₀ → (∀ a b, a < b → ¬ (a = a₀ ∧ b = b₀) → P a b = 0) → (∑ a, ∑ b, if a < b then P a b else 0) = P a₀ b₀ := fun a₀ b₀ h z => by
      rw [Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun b _ => by split_ifs with q; exacts [z a b q fun e => ha e.1, rfl]) (by simp),
        Finset.sum_eq_single b₀ (fun b _ hb => by split_ifs with q; exacts [z a₀ b q fun e => hb e.2, rfl]) (by simp), if_pos h]
    have zero : ∀ a b, a < b → ¬ (a = x ∧ b = y) → ¬ (a = y ∧ b = x) → P a b = 0 := fun a b ab h1 h2 => by
      have no : ∀ (p q : Prop) [Decidable p] [Decidable q], ¬ (p ∧ q) → (if p then (1 : 𝔾) else 0) * (if q then 1 else 0) = 0 := fun p q _ _ h => by
        by_cases hp : p
        · rw [if_neg fun hq => h ⟨hp, hq⟩, mul_zero]
        · rw [if_neg hp, zero_mul]
      simp only [P, δ]
      rw [no _ _ fun h => xy (h.1.trans h.2.symm), no _ _ fun h => xy (h.1.trans h.2.symm), no _ _ fun h => h1 ⟨h.1.symm, h.2.symm⟩, no _ _ fun h => h2 ⟨h.2.symm, h.1.symm⟩]; ring
    rcases lt_or_gt_of_ne xy with h | h
    · rw [only x y h fun a b ab q => zero a b ab q fun e => by rw [e.1, e.2] at ab; exact absurd ab (_root_.not_lt.2 h.le)]
      simp [P, δ, xy, Ne.symm xy]
    · rw [only y x h fun a b ab q => zero a b ab (fun e => by rw [e.1, e.2] at ab; exact absurd ab (_root_.not_lt.2 h.le)) q]
      simp [P, δ, xy, Ne.symm xy, mirror y x]

end Minimal.Stages
#print axioms Minimal.Stages.in_rows
