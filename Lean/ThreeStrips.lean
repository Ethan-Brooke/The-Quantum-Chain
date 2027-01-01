/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NothingLostPlainly

/-!
**Three strips are not enough.**

On three strips there is another rule that keeps all the rules of `WhatIsDoneElsewhere`, and so the plain ones too, and is not the squares (`three_are_not_enough`, `once_and_twice`).
It goes by how often two divides a number. Each strip's number is two squares added. If the whole is two squares added as well, then of the three numbers just one is odd, or just two are, and that settles the parts (`three_parts`).
On four strips it fails, as it must: one, one, one and two make five (`four_parts_do_not`).
-/
set_option autoImplicit false
open Complex

namespace Minimal.Stages.Own.Plain
open Simple (turn val)

/-! ## 1. How often two divides -/

/-- two squares added -/
def Two (m : ℕ) : Prop := ∃ a b : ℕ, m = a ^ 2 + b ^ 2
theorem two_half {m : ℕ} (h : Two (2 * m)) : Two m := by
  obtain ⟨a, b, e⟩ := h
  wlog ab : b ≤ a generalizing a b
  · exact this b a (by omega) (by omega)
  have par : a % 2 = b % 2 := by
    have k : ∀ a : ℕ, a ^ 2 % 2 = a % 2 := fun a => by rcases Nat.mod_two_eq_zero_or_one a with x | x <;> simp [Nat.pow_mod, x]
    have := k a; have := k b; omega
  obtain ⟨u, hu⟩ : ∃ u, a = b + 2 * u := ⟨(a - b) / 2, by omega⟩
  refine ⟨b + u, u, ?_⟩; subst hu; nlinarith
theorem two_odd {m : ℕ} (h : Two m) (o : m % 2 = 1) : m % 4 = 1 := by
  obtain ⟨a, b, e⟩ := h
  have k : m % 4 = ((a % 4) ^ 2 + (b % 4) ^ 2) % 4 := by rw [e, Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b, ← Nat.add_mod]
  have := Nat.mod_lt a (show 4 > 0 by norm_num); have := Nat.mod_lt b (show 4 > 0 by norm_num)
  interval_cases a % 4 <;> interval_cases b % 4 <;> omega
theorem two_mul' {m k : ℕ} (hm : Two m) (hk : Two k) : Two (m * k) := by
  obtain ⟨a, b, rfl⟩ := hm; obtain ⟨c, d, rfl⟩ := hk
  refine ⟨a * c + b * d, ((a : ℤ) * d - b * c).natAbs, ?_⟩
  zify; rw [sq_abs]; ring
/-- a number that is two squares added once it is taken some such number of times -/
def TwoAt (T : ℕ) : Prop := ∃ k : ℕ, k ≠ 0 ∧ Two k ∧ Two (k * T)
theorem two_at_half {m : ℕ} : TwoAt (2 * m) → TwoAt m := fun ⟨k, k0, hk, h⟩ => ⟨k, k0, hk, two_half (by rwa [show 2 * (k * m) = k * (2 * m) by ring])⟩
theorem two_at_odd {T : ℕ} (h : TwoAt T) (o : T % 2 = 1) : T % 4 = 1 := by
  obtain ⟨k, k0, hk, h⟩ := h
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · obtain ⟨u, rfl⟩ : ∃ u, k = 2 * u := ⟨k / 2, by omega⟩
      exact ih u (by omega) (by omega) (two_half hk) (two_half (by rwa [← mul_assoc]))
    · have a := two_odd hk e
      have b := two_odd h (by rw [Nat.mul_mod, e, o])
      rw [Nat.mul_mod, a, one_mul, Nat.mod_mod] at b; exact b
theorem two_at_iff {N T : ℕ} (N0 : N ≠ 0) (hN : Two N) : TwoAt (N * T) ↔ TwoAt T :=
  ⟨fun ⟨k, k0, hk, h⟩ => ⟨k * N, mul_ne_zero k0 N0, two_mul' hk hN, by rwa [mul_assoc]⟩,
    fun ⟨k, k0, hk, h⟩ => ⟨k, k0, hk, by rw [show k * (N * T) = N * (k * T) by ring]; exact two_mul' hN h⟩⟩

/-- 1, 1/2, 1/4, 3/8, …: each is half of what the one before it leaves, from the second on -/
noncomputable def g : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | k + 2 => (1 - g (k + 1)) / 2
theorem g_between (k : ℕ) : 0 ≤ g k ∧ g k ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [g]
    | 1, _ => norm_num [g]
    | k + 2, ih => have := ih (k + 1) (by omega); constructor <;> rw [g] <;> linarith [this.1, this.2]
/-- how often two divides a number -/
def two_in : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then two_in ((n + 1) / 2) + 1 else 0
theorem v_odd {r : ℕ} (h : r % 2 = 1) : two_in r = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [two_in, if_neg (by omega)]
theorem v_twice {r : ℕ} (h : r ≠ 0) : two_in (2 * r) = two_in r + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * r = n + 1 := ⟨2 * r - 1, by omega⟩
  rw [hn, two_in, if_pos (by omega), ← hn, Nat.mul_div_cancel_left _ two_pos]
theorem v_mul {N r : ℕ} (N0 : N ≠ 0) (r0 : r ≠ 0) : two_in (N * r) = two_in N + two_in r := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.mod_two_eq_zero_or_one N with e | e
    · obtain ⟨u, rfl⟩ : ∃ u, N = 2 * u := ⟨N / 2, by omega⟩
      rw [mul_assoc, v_twice (mul_ne_zero (by omega) r0), v_twice (by omega), ih u (by omega) (by omega)]; ring
    · rw [v_odd e, zero_add]; clear ih
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        rcases Nat.mod_two_eq_zero_or_one r with f | f
        · obtain ⟨u, rfl⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
          rw [show N * (2 * u) = 2 * (N * u) by ring, v_twice (mul_ne_zero N0 (by omega)), v_twice (by omega), ih u (by omega) (by omega)]
        · rw [v_odd f, v_odd (by rw [Nat.mul_mod, e, f])]
/-- **the part of `r` in `T`** goes by how often two divides them -/
noncomputable def part (r T : ℕ) : ℝ := if r = 0 then 0 else if two_in T < two_in r then 0 else g (two_in T - two_in r)
theorem part_between (r T : ℕ) : 0 ≤ part r T ∧ part r T ≤ 1 := by
  unfold part; split_ifs
  · simp
  · simp
  · exact g_between _
theorem part_scaled {N : ℕ} (N0 : N ≠ 0) (r : ℕ) {T : ℕ} (T0 : T ≠ 0) : part (N * r) (N * T) = part r T := by
  unfold part
  by_cases r0 : r = 0
  · simp [r0]
  · rw [if_neg r0, if_neg (mul_ne_zero N0 r0), v_mul N0 r0, v_mul N0 T0, Nat.add_sub_add_left]
    simp only [add_lt_add_iff_left]
theorem v_even {r : ℕ} (r0 : r ≠ 0) (h : r % 2 = 0) : 1 ≤ two_in r := by
  obtain ⟨u, rfl⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  rw [v_twice (by omega)]; omega
theorem v_four {r : ℕ} (r0 : r ≠ 0) (h : r % 4 = 0) : 2 ≤ two_in r := by
  obtain ⟨u, rfl⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  rw [v_twice (by omega)]; have := v_even (r := u) (by omega) (by omega); omega
theorem v_just_two {r : ℕ} (h : r % 4 = 2) : two_in r = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  rw [v_twice (by omega), v_odd (by omega)]

/-- two odd ones and an even one -/
theorem odd_odd_even {r s t : ℕ} (hr : r % 4 = 1) (hs : s % 4 = 1) (ht : t % 2 = 0) : part r (r + s + t) + part s (r + s + t) + part t (r + s + t) = 1 := by
  have r0 : r ≠ 0 := by omega
  have s0 : s ≠ 0 := by omega
  have pr : part r (r + s + t) = g (two_in (r + s + t)) := by unfold part; rw [if_neg r0, v_odd (show r % 2 = 1 by omega), if_neg (Nat.not_lt_zero _), Nat.sub_zero]
  have ps : part s (r + s + t) = g (two_in (r + s + t)) := by unfold part; rw [if_neg s0, v_odd (show s % 2 = 1 by omega), if_neg (Nat.not_lt_zero _), Nat.sub_zero]
  rw [pr, ps]
  rcases (show t % 4 = 0 ∨ t % 4 = 2 by omega) with h | h
  · have pt : part t (r + s + t) = 0 := by
      unfold part; by_cases t0 : t = 0
      · rw [if_pos t0]
      · rw [if_neg t0, if_pos]; rw [v_just_two (show (r + s + t) % 4 = 2 by omega)]; exact v_four t0 h
    rw [pt, v_just_two (by omega)]; norm_num [g]
  · have t0 : t ≠ 0 := by omega
    have big := v_four (r := r + s + t) (by omega) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, two_in (r + s + t) = k + 2 := ⟨_, (Nat.sub_add_cancel big).symm⟩
    have pt : part t (r + s + t) = g (k + 1) := by
      unfold part; rw [if_neg t0, v_just_two h, hk, if_neg (by omega)]; congr 1
    rw [pt, hk, g]; ring
/-- one odd one and two even ones -/
theorem odd_even_even {r s t : ℕ} (hr : r % 2 = 1) (hs : s % 2 = 0) (ht : t % 2 = 0) : part r (r + s + t) + part s (r + s + t) + part t (r + s + t) = 1 := by
  have vT := v_odd (r := r + s + t) (by omega)
  have none : ∀ u, u % 2 = 0 → part u (r + s + t) = 0 := fun u hu => by
    unfold part; by_cases u0 : u = 0
    · rw [if_pos u0]
    · rw [if_neg u0, vT, if_pos (show 0 < two_in u from v_even u0 hu)]
  rw [none s hs, none t ht]; unfold part; rw [if_neg (by omega), vT, v_odd hr, if_neg (lt_irrefl 0)]; simp [g]

/-- **three parts make one,** if each number is two squares added and the whole is so too, or is so once taken so many times -/
theorem three_parts : ∀ T r s t : ℕ, r + s + t = T → T ≠ 0 → Two r → Two s → Two t → TwoAt T → part r T + part s T + part t T = 1 := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro r s t e T0 hr hs ht hT
    rcases Nat.mod_two_eq_zero_or_one r with a | a <;> rcases Nat.mod_two_eq_zero_or_one s with b | b <;> rcases Nat.mod_two_eq_zero_or_one t with c | c
    · obtain ⟨r', rfl⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
      obtain ⟨t', rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
      obtain ⟨T', rfl⟩ : ∃ u, T = 2 * u := ⟨r' + s' + t', by omega⟩
      have := ih T' (by omega) r' s' t' (by omega) (by omega) (two_half hr) (two_half hs) (two_half ht) (two_at_half hT)
      rwa [part_scaled two_ne_zero _ (by omega), part_scaled two_ne_zero _ (by omega), part_scaled two_ne_zero _ (by omega)]
    · have := odd_even_even (r := t) (s := r) (t := s) c a b
      rw [show t + r + s = T by omega] at this; linarith
    · have := odd_even_even (r := s) (s := r) (t := t) b a c
      rw [show s + r + t = T by omega] at this; linarith
    · have := odd_odd_even (r := s) (s := t) (t := r) (two_odd hs b) (two_odd ht c) a
      rw [show s + t + r = T by omega] at this; linarith
    · have := odd_even_even (r := r) (s := s) (t := t) a b c
      rw [e] at this; exact this
    · have := odd_odd_even (r := r) (s := t) (t := s) (two_odd hr a) (two_odd ht c) b
      rw [show r + t + s = T by omega] at this; linarith
    · have := odd_odd_even (r := r) (s := s) (t := t) (two_odd hr a) (two_odd hs b) c
      rw [e] at this; exact this
    · have h1 := two_odd hr a; have h2 := two_odd hs b; have h3 := two_odd ht c; have h4 := two_at_odd hT (by omega); omega
/-- **four don't:** one, one, one and two make five -/
theorem four_parts_do_not : Two 1 ∧ Two 2 ∧ Two 5 ∧ part 1 5 + part 1 5 + part 1 5 + part 2 5 = 3 := by
  have v5 : two_in 5 = 0 := v_odd (by norm_num)
  have v1 : two_in 1 = 0 := v_odd (by norm_num)
  have v2 : two_in 2 = 1 := v_just_two (by norm_num)
  refine ⟨⟨1, 0, by norm_num⟩, ⟨1, 1, by norm_num⟩, ⟨2, 1, by norm_num⟩, ?_⟩
  norm_num [part, v5, v1, v2, g]

/-! ## 2. The rule on three strips -/

/-- half the square of what some moments come to: two squares added -/
def size (l : List (Bool × Bool)) : ℕ := ((l.count (true, true) : ℤ) - l.count (false, false)).natAbs ^ 2 + ((l.count (false, true) : ℤ) - l.count (true, false)).natAbs ^ 2
theorem size_two (l : List (Bool × Bool)) : Two (size l) := ⟨_, _, rfl⟩
theorem size_is (l : List (Bool × Bool)) : normSq (comesTo l) = 2 * size l := by
  have a : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    have := Int.natAbs_sq z; rw [← Int.cast_natCast (R := ℝ)]; exact_mod_cast this
  rw [by_counts, normSq_mul, size]; push_cast; rw [a, a]
  simp [normSq_apply]; ring
theorem size_zero {l : List (Bool × Bool)} : size l = 0 ↔ comesTo l = 0 := by
  rw [← normSq_eq_zero, size_is]; norm_cast; omega
theorem size_none : size [] = 0 := by simp [size]
theorem same_size {l r : List (Bool × Bool)} (e : comesTo l = comesTo r) : size l = size r := by
  have := size_is l; rw [e, size_is] at this; exact_mod_cast (mul_left_cancel₀ two_ne_zero this).symm
def whole3 (x : Runs 3) : ℕ := ∑ s, size (x s)

open Classical in
/-- **another rule for three strips** -/
noncomputable def other (x : Runs 3) (o : Fin 3) : ℝ := if TwoAt (whole3 x) then part (size (x o)) (whole3 x) else size (x o) / whole3 x
theorem other_between (x : Runs 3) (o : Fin 3) : 0 ≤ other x o ∧ other x o ≤ 1 := by
  unfold other; split_ifs with h
  · exact part_between _ _
  · have le : size (x o) ≤ whole3 x := Finset.single_le_sum (f := fun s => size (x s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast le) (by positivity)⟩
theorem other_by_sizes {x y : Runs 3} (e : ∀ s, comesTo (x s) = comesTo (y s)) : other x = other y := by
  have w : whole3 x = whole3 y := Finset.sum_congr rfl fun s _ => same_size (e s)
  funext o; unfold other; rw [w, same_size (e o)]
theorem other_one (x : Runs 3) (s : Fin 3) (hs : comesTo (x s) ≠ 0) : ∑ o, other x o = 1 := by
  have T0 : whole3 x ≠ 0 := fun e => hs (size_zero.1 (Finset.sum_eq_zero_iff.1 e s (Finset.mem_univ s)))
  unfold other; split_ifs with h
  · rw [Fin.sum_univ_three]; exact three_parts _ _ _ _ (by rw [whole3, Fin.sum_univ_three]) T0 (size_two _) (size_two _) (size_two _) h
  · rw [← Finset.sum_div, ← Nat.cast_sum]; exact div_self (by exact_mod_cast T0)
theorem other_elsewhere (F : List (Doing 3)) (c : Fin 3) (lost : NothingLost F) (hc : LeftAlone F c) (x : Runs 3) : other (allOf F x) c = other x c := by
  obtain ⟨N, N0, hN⟩ := lost
  have own : ∀ y : Runs 3, size (allOf F y c) = N * size (y c) := fun y => by
    have := its_own hc hN y; rw [size_is, size_is] at this; exact_mod_cast (show (size (allOf F y c) : ℝ) = N * size (y c) by linarith)
  have all : whole3 (allOf F x) = N * whole3 x := by
    have := whole hN x; simp only [size_is, ← Finset.mul_sum] at this
    unfold whole3; exact_mod_cast (show ∑ s, (size (allOf F x s) : ℝ) = N * ∑ s, (size (x s) : ℝ) by linarith)
  have tN : Two N := by
    have := size_two (allOf F (fun _ => [(true, true)]) c)
    rwa [own, show size [(true, true)] = 1 by simp [size], mul_one] at this
  unfold other; rw [own, all]
  have iff : TwoAt (N * whole3 x) ↔ TwoAt (whole3 x) := two_at_iff N0.ne' tN
  by_cases T0 : whole3 x = 0
  · have : size (x c) = 0 := Finset.sum_eq_zero_iff.1 T0 c (Finset.mem_univ c)
    have p0 : part 0 0 = 0 := by simp [part]
    simp [T0, this, p0]
  by_cases h : TwoAt (whole3 x)
  · rw [if_pos h, if_pos (iff.2 h), part_scaled N0.ne' _ T0]
  · rw [if_neg h, if_neg fun e => h (iff.1 e)]; push_cast; exact mul_div_mul_left _ _ (by positivity)

/-- **it keeps all those rules** -/
theorem three_are_not_enough : NoTrace other where
  order x y e := other_by_sizes fun s => ((e s).map val).sum_eq
  round x s _ := other_by_sizes fun t => by
    by_cases e : t = s
    · subst e; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
    · rw [Function.update_of_ne e]
  nothing x s e := by unfold other; simp [e, size_none, part]
  one := other_one
  elsewhere := other_elsewhere
/-- and the plain ones -/
theorem nor_said_plainly : Raw Alike other where
  told x y e := other_by_sizes fun s => alike_sum (e s)
  round := three_are_not_enough.round
  nothing := three_are_not_enough.nothing
  one := other_one
  elsewhere F c lost := other_elsewhere F c (by_the_sums lost)
/-- **and it is not the squares.** Twice at the first strip, once at the second: never found at the first. The squares say four times in five -/
theorem once_and_twice : other ![[(true, true), (true, true)], [(true, true)], []] = ![0, 1, 0] ∧ shares ![[(true, true), (true, true)], [(true, true)], []] 0 = 4 / 5 := by
  have z1 : size [(true, true), (true, true)] = 4 := by simp [size]
  have z2 : size [(true, true)] = 1 := by simp [size]
  have w : whole3 ![[(true, true), (true, true)], [(true, true)], []] = 5 := by simp [whole3, Fin.sum_univ_three, z1, z2, size_none]
  have t5 : TwoAt 5 := ⟨1, one_ne_zero, ⟨1, 0, by norm_num⟩, ⟨2, 1, by norm_num⟩⟩
  have v5 : two_in 5 = 0 := v_odd (by norm_num)
  have v1 : two_in 1 = 0 := v_odd (by norm_num)
  have v4 : 0 < two_in 4 := by have := v_four (r := 4) (by norm_num) (by norm_num); omega
  constructor
  · funext o; unfold other; rw [w, if_pos t5]; fin_cases o
    · show part (size [(true, true), (true, true)]) 5 = 0
      rw [z1]; unfold part; rw [if_neg (by norm_num), v5, if_pos v4]
    · show part (size [(true, true)]) 5 = 1
      rw [z2]; unfold part; rw [if_neg (by norm_num), v5, v1]; simp [g]
    · show part (size []) 5 = 0
      rw [size_none]; simp [part]
  · unfold shares; simp only [size_is, Fin.sum_univ_three]
    show 2 * (size [(true, true), (true, true)] : ℝ) / (2 * (size [(true, true), (true, true)] : ℝ) + 2 * (size [(true, true)] : ℝ) + 2 * (size [] : ℝ)) = 4 / 5
    rw [z1, z2, size_none]; norm_num
end Minimal.Stages.Own.Plain

#print axioms Minimal.Stages.Own.Plain.three_parts
#print axioms Minimal.Stages.Own.Plain.four_parts_do_not
#print axioms Minimal.Stages.Own.Plain.other_between
#print axioms Minimal.Stages.Own.Plain.three_are_not_enough
#print axioms Minimal.Stages.Own.Plain.nor_said_plainly
#print axioms Minimal.Stages.Own.Plain.once_and_twice
