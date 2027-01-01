/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsUndone

/-!
**That nothing keeps the order of the moments need not be put in.**

What is put in, for any number of strips and only where not everything cancels: it's found somewhere, and what is done among the other strips isn't noticed at this one (T4). And there is room: the shares stay as they are when there are more places, where it hasn't been.
Then how often it's found at each strip goes by what each strip comes to and by how many moments it has had, and by nothing else (`by_sum_and_number`). So the order of the moments is nothing (`the_order_is_nothing`), and so is which two sides came together (`the_two_sides_are_nothing`). No mirror is needed for this. With the mirror the squares follow, for any number of strips (`the_squares`).
The room comes from an idle marker put beside the run, one after another (`room_from_markers`). That an idle marker changes nothing is itself a result from the two sentences said of two occupants, and is asked for here.

How it goes. Leave strip `c` alone, and mix the others so that each has as many moments as there are ways, and a sum of one size. Whatever the order of its moments is, such a strip is a single moment gone those ways. So what `c` shows is what it shows beside single moments, and a single moment has no order.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Order
open Simple (turn val)
open Minimal.Stages.Own.Two.Back (crossed crossed_succ)
local notation "G" => GaussianInt
variable {n : ℕ}

/-! ## 1. What loses nothing, by its numbers -/

theorem lossless_by {F : List (Doing n)} {A : Fin n → Fin n → ℂ} (hs : ∀ v i, sums F v i = ∑ t, A i t * v t) {N : ℕ} (N0 : 0 < N)
    (hA : ∀ a b, ∑ s, star (A s a) * A s b = if a = b then (N : ℂ) else 0) : NothingLost F := by
  refine nothing_lost N0 fun z => funext fun u => ?_
  have k := there_and_back F (Pi.single u 1) (sums F z)
  rw [Finset.sum_eq_single (f := fun s => star ((Pi.single u 1 : Fin n → ℂ) s) * sums (F.map Doing.back) (sums F z) s) u (fun b _ bu => by simp [Pi.single_eq_of_ne bu]) (by simp)] at k
  simp only [Pi.single_eq_same, star_one, one_mul] at k
  rw [← k]
  have e : ∀ s, sums F (Pi.single u 1) s = A s u := fun s => by rw [hs, Finset.sum_eq_single u (fun b _ bu => by simp [Pi.single_eq_of_ne bu]) (by simp)]; simp
  simp only [e, hs z, Finset.mul_sum]; rw [Finset.sum_comm]
  calc ∑ t, ∑ s, star (A s u) * (A s t * z t) = ∑ t, (∑ s, star (A s u) * A s t) * z t := by simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by simp only [hA, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_flatMap {ι κ : Type*} (L : List ι) (f : ι → List κ) (g : κ → ℕ) : ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

/-- how many steps lead from the first side to a side -/
def stp : Bool × Bool → ℕ | (true, true) => 0 | (false, true) => 1 | (false, false) => 2 | (true, false) => 3
theorem stp_is (m : Bool × Bool) : turn^[stp m] (true, true) = m := by revert m; decide
theorem stp_val (m : Bool × Bool) : I ^ stp m * (1 + I) = val m := by
  obtain ⟨x, y⟩ := m; cases x <;> cases y <;> simp [stp, val, I_pow_three] <;> ring_nf <;> simp <;> ring

/-! ## 2. Mixing the others, so that they come out level -/

/-- they stay where they are outside `K` -/
def Keeps (K : Finset (Fin n)) (p : Equiv.Perm (Fin n)) : Prop := ∀ i, i ∉ K → p i = i
instance (K : Finset (Fin n)) (p : Equiv.Perm (Fin n)) : Decidable (Keeps K p) := by unfold Keeps; infer_instance

theorem keeps_sum {K : Finset (Fin n)} {p : Equiv.Perm (Fin n)} (h : Keeps K p) (f : Fin n → ℕ) : ∑ i ∈ K, f (p i) = ∑ i ∈ K, f i := by
  have a := Equiv.sum_comp p f
  rw [← Finset.sum_add_sum_compl K, ← Finset.sum_add_sum_compl K f, Finset.sum_congr (s₁ := Kᶜ) rfl fun i hi => by rw [h i (Finset.mem_compl.1 hi)]] at a
  exact Nat.add_right_cancel a

/-- every way of changing places in `K` -/
def around (K : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (Keeps K)
theorem in_around {K : Finset (Fin n)} {p : Equiv.Perm (Fin n)} : p ∈ around K ↔ Keeps K p := by simp [around]
theorem one_around (K : Finset (Fin n)) : 1 ∈ around K := in_around.2 fun _ _ => rfl

theorem all_alike {K : Finset (Fin n)} {i : Fin n} (hi : i ∈ K) (f : Fin n → ℕ) : K.card * ∑ p ∈ around K, f (p i) = (around K).card * ∑ j ∈ K, f j := by
  have same : ∀ j ∈ K, ∑ p ∈ around K, f (p j) = ∑ p ∈ around K, f (p i) := fun j hj => by
    refine Finset.sum_bij' (fun p _ => p * Equiv.swap i j) (fun p _ => p * Equiv.swap i j) ?_ ?_ ?_ ?_ ?_
    all_goals intro p hp
    · refine in_around.2 fun k hk => ?_
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e => hk (by rw [e]; exact hi)) (fun e => hk (by rw [e]; exact hj))]; exact in_around.1 hp k hk
    · refine in_around.2 fun k hk => ?_
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e => hk (by rw [e]; exact hi)) (fun e => hk (by rw [e]; exact hj))]; exact in_around.1 hp k hk
    · simp [mul_assoc]
    · simp [mul_assoc]
    · simp
  calc K.card * ∑ p ∈ around K, f (p i) = ∑ j ∈ K, ∑ p ∈ around K, f (p j) := by rw [Finset.sum_congr rfl same, Finset.sum_const, smul_eq_mul]
    _ = ∑ p ∈ around K, ∑ j ∈ K, f (p j) := Finset.sum_comm
    _ = _ := by rw [Finset.sum_congr rfl (fun p hp => keeps_sum (in_around.1 hp) f : ∀ p ∈ around K, ∑ j ∈ K, f (p j) = ∑ j ∈ K, f j), Finset.sum_const, smul_eq_mul]

/-- a thing done, twice; or two that cancel, with the places changed first -/
def one (p : Equiv.Perm (Fin n)) (P : Doing n) : List (Doing n) := if p = 1 then [P, P] else [⟨p.trans P.src, fun _ => 0⟩, ⟨p.trans P.src, fun _ => 2⟩]
/-- the same list, made level: all the places of `K` get as much of everything -/
noncomputable def level (K : Finset (Fin n)) (F : List (Doing n)) : List (Doing n) := (around K).toList.flatMap fun p => F.flatMap (one p)

theorem one_src {p : Equiv.Perm (Fin n)} {P Q : Doing n} (h : Q ∈ one p P) (i : Fin n) : Q.src i = P.src (p i) := by
  unfold one at h; split_ifs at h with e
  · subst e; simp at h; subst h; rfl
  · simp at h; rcases h with rfl | rfl <;> rfl
theorem level_does (K : Finset (Fin n)) (F : List (Doing n)) (v : Fin n → ℂ) (i : Fin n) : sums (level K F) v i = 2 * sums F v i := by
  have o : ∀ p, sums (F.flatMap (one p)) v i = if p = 1 then 2 * sums F v i else 0 := fun p => by
    rw [sums_flatMap]
    have : ∀ P, sums (one p P) v i = if p = 1 then 2 * (I ^ P.steps i * v (P.src i)) else 0 := fun P => by
      unfold one; split_ifs <;> simp [sums]; ring
    simp only [this]; split_ifs
    · rw [List.sum_map_mul_left]; rfl
    · simp
  rw [level, sums_flatMap]; simp only [o]
  rw [Finset.sum_map_toList, Finset.sum_ite_eq', if_pos (one_around K)]
theorem level_length (K : Finset (Fin n)) (F : List (Doing n)) : (level K F).length = (around K).card * (2 * F.length) := by
  have o : ∀ (p : Equiv.Perm (Fin n)) (P : Doing n), (one p P).length = 2 := fun p P => by unfold one; split_ifs <;> rfl
  simp only [level, List.length_flatMap, o, List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]; ring
theorem level_row {K : Finset (Fin n)} {F : List (Doing n)} (hF : ∀ P ∈ F, Keeps K P.src) {x : Runs n} (hx : ∑ i ∈ K, (x i).length = K.card) {i : Fin n} (hi : i ∈ K) : (allOf (level K F) x i).length = (level K F).length := by
  have K0 : 0 < K.card := Finset.card_pos.2 ⟨i, hi⟩
  have o : ∀ (p : Equiv.Perm (Fin n)) (P : Doing n), ((one p P).map fun Q => (x (Q.src i)).length).sum = 2 * (x (P.src (p i))).length := fun p P => by
    unfold one; split_ifs with e
    · subst e; simp; ring
    · simp; ring
  rw [moments_of, level_length, level, sum_flatMap]
  simp only [sum_flatMap, o]
  rw [Finset.sum_map_toList]
  have sw : ∀ F : List (Doing n), (∀ P ∈ F, Keeps K P.src) → ∑ p ∈ around K, (F.map fun P => 2 * (x (P.src (p i))).length).sum = (around K).card * (2 * F.length) := fun F hF => by
    induction F with
    | nil => simp
    | cons P F ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      rw [ih fun Q hQ => hF Q (List.mem_cons_of_mem _ hQ), ← Finset.mul_sum]
      have a := all_alike hi fun j => (x (P.src j)).length
      rw [keeps_sum (hF P List.mem_cons_self) fun j => (x j).length, hx, Nat.mul_comm (around K).card] at a
      rw [Nat.eq_of_mul_eq_mul_left K0 a]; ring
  exact sw F hF

/-! ## 3. A pattern that makes the sums alike -/

/-- **given sums whose squares add to the number of strips in `K`, there is a pattern that loses nothing, stays in `K`, and makes every sum of `K` the same** -/
theorem makes_alike (K : Finset (Fin n)) (z : Fin n → G) (hz : ∑ i ∈ K, sq (z i) = K.card) :
    ∃ (M : Fin n → Fin n → G) (h : G), 0 < sq h ∧ (∀ a b, ∑ s, star (M s a) * M s b = if a = b then star h * h else 0) ∧ (∀ s ∈ K, ∑ t ∈ K, M s t * z t = h) ∧
      (∀ s t, M s t ≠ 0 → s ≠ t → s ∈ K ∧ t ∈ K) ∧ ∀ s, s ∉ K → M s s = h := by
  have own : ∀ v : G, star v * v = ((sq v : ℤ) : G) := fun v => by
    ext
    · simp [sq, Zsqrtd.re_mul]
    · simp [Zsqrtd.im_mul]; ring
  obtain ⟨u, hu⟩ : ∃ u : Fin n → G, ∀ s, u s = if s ∈ K then z s - 1 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : G, g = ∑ t ∈ K, star (u t) * z t := ⟨_, rfl⟩
  have uu : ∑ s, star (u s) * u s = g + star g := by
    have a : ∑ s, star (u s) * u s = ∑ s ∈ K, star (u s) * u s := (Finset.sum_subset (Finset.subset_univ K) fun s _ hs => by rw [hu, if_neg hs]; simp).symm
    have b : ∑ s ∈ K, star (z s) * z s = ∑ s ∈ K, (1 : G) := by
      simp only [own]; rw [← Int.cast_sum, hz]; simp
    rw [a, hg, star_sum, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← sub_eq_zero.2 b.symm, ← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [hu, if_pos hs, star_mul, star_star, star_sub, star_one]; ring
  by_cases g0 : g = 0
  · have : ∑ s, sq (u s) = 0 := by
      have : ((∑ s, sq (u s) : ℤ) : G) = 0 := by push_cast; simp only [← own]; rw [uu, g0]; simp
      exact_mod_cast this
    have z1 : ∀ s ∈ K, z s = 1 := fun s hs => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg' (u s)).1 this s (Finset.mem_univ s)
      have : u s = 0 := by
        simp only [sq] at this; exact Zsqrtd.ext (by simp; nlinarith [mul_self_nonneg (u s).re, mul_self_nonneg (u s).im]) (by simp; nlinarith [mul_self_nonneg (u s).re, mul_self_nonneg (u s).im])
      rw [hu, if_pos hs] at this; exact sub_eq_zero.1 this
    refine ⟨fun s t => if s = t then 1 else 0, 1, by simp [sq], fun a b => ?_, fun s hs => ?_, fun s t h st => absurd (if_neg st) h, fun s _ => if_pos rfl⟩
    · by_cases ab : a = b
      · subst ab; simp [apply_ite star]
      · simp [apply_ite star, ab, Ne.symm ab]
    · simp [hs, z1 s hs]
  · have pos : 0 < sq g := by
      refine lt_of_le_of_ne (sq_nonneg' g) fun h0 => g0 ?_
      simp only [sq] at h0; exact Zsqrtd.ext (by simp; nlinarith [mul_self_nonneg g.re, mul_self_nonneg g.im]) (by simp; nlinarith [mul_self_nonneg g.re, mul_self_nonneg g.im])
    refine ⟨fun s t => (if s = t then g else 0) - u s * star (u t), g, pos, fun a b => ?_, fun s hs => ?_, fun s t h st => ?_, fun s hs => by simp [hu, hs]⟩
    · have : ∀ s, star ((if s = a then g else 0) - u s * star (u a)) * ((if s = b then g else 0) - u s * star (u b)) =
          (if s = a then (if a = b then star g * g else 0) - star g * u a * star (u b) else 0) - (if s = b then g * u a * star (u b) else 0) + u a * star (u b) * (star (u s) * u s) := fun s => by
        rw [star_sub, star_mul, star_star, apply_ite star, star_zero]
        by_cases sa : s = a <;> by_cases sb : s = b
        · subst sa; subst sb; simp; ring
        · subst sa; simp [sb]; ring
        · subst sb; simp [sa]; ring
        · simp [sa, sb]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, uu]
      split_ifs <;> ring
    · simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, hs, if_true, mul_assoc, ← Finset.mul_sum]
      rw [← hg, hu, if_pos hs]; ring
    · simp only [if_neg st, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero, not_or] at h
      refine ⟨by_contra fun k => h.1 (by rw [hu, if_neg k]), by_contra fun k => h.2 (by rw [hu, if_neg k]; simp)⟩

theorem pattern_keeps {K : Finset (Fin n)} {M : Fin n → Fin n → G} (hM : ∀ s t, M s t ≠ 0 → s ≠ t → s ∈ K ∧ t ∈ K) : ∀ P ∈ pattern M, Keeps K P.src := by
  intro P hP
  simp only [pattern, List.mem_flatMap, List.mem_finRange, true_and] at hP
  obtain ⟨s, t, k, hk, hP⟩ := hP
  have M0 : M s t ≠ 0 := fun e => by rw [e] at hk; simp [ks] at hk
  have src : P.src = Equiv.swap s t := by simp only [hand, List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl <;> rfl
  intro i hi
  rw [src]
  by_cases st : s = t
  · subst st; simp
  · obtain ⟨a, b⟩ := hM s t M0 st
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hi (by rw [e]; exact a)) fun e => hi (by rw [e]; exact b)

/-! ## 4. Beside single moments -/

/-- strip `c` as it is, one moment at each strip of `K`, and nothing elsewhere -/
def besideSingles (l : List (Bool × Bool)) (c : Fin n) (K : Finset (Fin n)) : Runs n := fun i => if i = c then l else if i ∈ K then [(true, true)] else []

theorem by_the_list {α β : Type*} (l : List α) (f : α → List β) : (List.finRange l.length).flatMap (fun j => f (l.get j)) = l.flatMap f := by
  have : l = (List.finRange l.length).map l.get := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_; simp
  conv_rhs => rw [this]
  rw [List.flatMap_map]
theorem one_by_one (l : List (Bool × Bool)) {m : ℕ} (h : l.length = m) : (List.finRange m).flatMap (fun j : Fin m => [l.getD j (true, true)]) = l := by
  subst h
  have := by_the_list l fun a => [a]
  simp only [List.get_eq_getElem, List.flatMap_singleton'] at this
  conv_rhs => rw [← this]
  exact List.flatMap_congr fun j _ => by simp

theorem num_ne {h : G} (h0 : 0 < sq h) : num h ≠ 0 := fun e => by have := normSq_num h; rw [e, map_zero] at this; have : (sq h : ℝ) = 0 := this.symm; norm_cast at this; omega

/-- **what `c` shows goes by its own moments, and by how many and how much the others are, and by nothing else.** Let the others have as many moments in all as there are strips in `K`, and squares that add to the same number. Then `c` shows what it shows beside one single moment at each strip of `K` -/
theorem beside_singles {q : Runs n → Fin n → ℝ} (el : ∀ F c, NothingLost F → LeftAlone F c → ∀ x : Runs n, NotAll x → q (allOf F x) c = q x c)
    {x : Runs n} {c : Fin n} {K : Finset (Fin n)} (cK : c ∉ K) (K0 : K.Nonempty) (z : Fin n → G) (hz : ∀ i ∈ K, comesTo (x i) = (1 + I) * num (z i)) (out : ∀ i, i ∉ K → i ≠ c → x i = [])
    (len : ∑ i ∈ K, (x i).length = K.card) (nor : ∑ i ∈ K, sq (z i) = K.card) : q x c = q (besideSingles (x c) c K) c := by
  obtain ⟨M, h, h0, hM, alike, stays, rest⟩ := makes_alike K z nor
  have x0 : NotAll x := by
    by_contra no
    have : ∀ i ∈ K, sq (z i) = 0 := fun i hi => by
      have : comesTo (x i) = 0 := by_contra fun e => no ⟨i, e⟩
      rw [hz i hi] at this
      by_contra e
      exact mul_ne_zero one_I (num_ne (lt_of_le_of_ne (sq_nonneg' _) (Ne.symm e))) this
    rw [Finset.sum_eq_zero this] at nor
    have := Finset.card_pos.2 K0; omega
  have hh : ((16 * (sq h).toNat : ℕ) : ℂ) = 16 * (star (num h) * num h) := by
    rw [as_a_product, normSq_num]; push_cast
    have : (((sq h).toNat : ℤ) : ℂ) = (sq h : ℂ) := by rw [Int.toNat_of_nonneg h0.le]
    push_cast at this ⊢; rw [this]
  have N0 : 0 < 16 * (sq h).toNat := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = level K (pattern M) := ⟨_, rfl⟩
  have kP := pattern_keeps stays
  have does : ∀ v i, sums L v i = ∑ t, 4 * num (M i t) * v t := fun v i => by
    rw [hL, level_does, pattern_does]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have srcL : ∀ P ∈ L, ∀ i, i ∉ K → P.src i = i := fun P hP i hi => by
    rw [hL] at hP; simp only [level, List.mem_flatMap, Finset.mem_toList] at hP
    obtain ⟨p, hp, Q, hQ, hP⟩ := hP
    rw [one_src hP, in_around.1 hp i hi, kP Q hQ i hi]
  have num_star : ∀ v : G, num (star v) = star (num v) := fun v => by simp [num, Zsqrtd.re_star, Zsqrtd.im_star]
  have lostL : NothingLost L := lossless_by does N0 fun a b => by
    have e := congrArg num (hM a b)
    rw [num_sum] at e; simp only [num_mul, num_star] at e
    calc ∑ s, star (4 * num (M s a)) * (4 * num (M s b)) = 16 * ∑ s, star (num (M s a)) * num (M s b) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [star_mul]; simp; ring
      _ = _ := by rw [e, hh]; split_ifs <;> simp [num_mul, num_star, num_zero]
  obtain ⟨w, hw⟩ : ∃ w, w = allOf L x := ⟨_, rfl⟩
  have rowlen : ∀ i ∈ K, (w i).length = L.length := fun i hi => by rw [hw, hL]; exact level_row kP len hi
  have rowsum : ∀ i ∈ K, comesTo (w i) = (1 + I) * (4 * num h) := fun i hi => by
    rw [hw, comesTo_allOf, does, ← alike i hi, num_sum, ← Finset.sum_subset (Finset.subset_univ K) fun t _ ht => by
      have : M i t = 0 := by_contra fun e => ht (stays i t e fun it => ht (it ▸ hi)).2
      rw [this, num_zero]; ring]
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht => by rw [hz t ht, num_mul]; ring
  -- the same again, as single moments gone each its own steps
  let E : List (Doing n) := (List.finRange L.length).map fun j : Fin L.length => ⟨1, fun i => if i ∈ K then stp ((w i).getD j (true, true)) else (L.get j).steps c⟩
  have made : allOf E (besideSingles (x c) c K) = w := by
    funext i
    have a : allOf E (besideSingles (x c) c K) i = (List.finRange L.length).flatMap fun j : Fin L.length => (besideSingles (x c) c K i).map turn^[if i ∈ K then stp ((w i).getD j (true, true)) else (L.get j).steps c] := by
      simp [allOf, E, List.flatMap_map]
    rw [a]
    by_cases ic : i = c
    · subst ic
      simp only [besideSingles, if_true, if_neg cK]
      rw [by_the_list L fun P => (x i).map turn^[P.steps i], hw, allOf]
      exact List.flatMap_congr fun P hP => by rw [srcL P hP i cK]
    · by_cases iK : i ∈ K
      · simp only [besideSingles, if_neg ic, if_pos iK, List.map_cons, List.map_nil, stp_is]
        exact one_by_one _ (rowlen i iK)
      · simp only [besideSingles, if_neg ic, if_neg iK, List.map_nil]
        have e1 : (L.flatMap fun P => (x (P.src i)).map turn^[P.steps i]) = [] := List.flatMap_eq_nil_iff.2 fun P hP => by rw [srcL P hP i iK, out i iK ic]; rfl
        rw [hw]; show _ = L.flatMap fun P => (x (P.src i)).map turn^[P.steps i]
        rw [e1]; simp
  let p : Fin n → ℂ := fun i => (E.map fun P => I ^ P.steps i).sum
  have doesE : ∀ v i, sums E v i = p i * v i := fun v i => by
    have : ∀ P ∈ E, P.src = 1 := fun P hP => by simp only [E, List.mem_map] at hP; obtain ⟨j, _, rfl⟩ := hP; rfl
    simp only [sums, p]; rw [← List.sum_map_mul_right]; congr 1
    exact List.map_congr_left fun P hP => by rw [this P hP]; rfl
  have size : ∀ i, p i = 4 * num h := fun i => by
    by_cases iK : i ∈ K
    · have a := rowsum i iK
      rw [← made, comesTo_allOf, doesE] at a
      have ic : i ≠ c := fun e => cK (e ▸ iK)
      simp only [besideSingles, if_neg ic, if_pos iK] at a
      have b : comesTo [(true, true)] = 1 + I := by simp [comesTo, val]
      rw [b, mul_comm] at a; exact mul_left_cancel₀ one_I a
    · have a := does (Pi.single c 1) c
      rw [Finset.sum_eq_single c (fun b _ bc => by simp [Pi.single_eq_of_ne bc]) (by simp), rest c cK] at a
      simp only [Pi.single_eq_same, mul_one] at a
      rw [← a]; simp only [p, E, sums, List.map_map]
      have b : L.map (fun P => I ^ P.steps c * (Pi.single c 1 : Fin n → ℂ) (P.src c)) = L.map fun P => I ^ P.steps c := List.map_congr_left fun P hP => by rw [srcL P hP c cK]; simp
      rw [b]
      have d : L.map (fun P => I ^ P.steps c) = (List.finRange L.length).map fun j => I ^ (L.get j).steps c := by
        conv_lhs => rw [show L = (List.finRange L.length).map L.get from List.ext_getElem (by simp) fun k h1 h2 => by simp]
        rw [List.map_map]; rfl
      rw [d]; congr 1; exact List.map_congr_left fun j _ => by simp [iK]
  have lostE : NothingLost E := lossless_by (A := fun i t => if i = t then p i else 0) (fun v i => by rw [doesE]; simp) N0 fun a b => by
    rw [hh]
    by_cases ab : a = b
    · subst ab; rw [if_pos rfl, Finset.sum_eq_single a (fun s _ sa => by simp [sa]) (by simp)]; simp [size]; ring
    · rw [if_neg ab]; refine Finset.sum_eq_zero fun s _ => ?_
      by_cases sa : s = a
      · subst sa; simp [ab]
      · simp [sa]
  have aloneL : LeftAlone L c := fun P hP => srcL P hP c cK
  have aloneE : LeftAlone E c := fun P hP => by simp only [E, List.mem_map] at hP; obtain ⟨j, _, rfl⟩ := hP; rfl
  have Z0 : NotAll (besideSingles (x c) c K) := by
    obtain ⟨i, hi⟩ := K0
    have ic : i ≠ c := fun e => cK (e ▸ hi)
    exact ⟨i, by simp only [besideSingles, if_neg ic, if_pos hi]; simp [comesTo, val]; exact one_I⟩
  rw [← el L c lostL aloneL x x0, ← hw, ← made]
  exact el E c lostE aloneE _ Z0

/-! ## 5. Room, and any run at all -/

/-- a run set down among more places, where it hasn't been -/
noncomputable def among {N : ℕ} (e : Fin n ↪ Fin N) (x : Runs n) : Runs N := Function.extend e x fun _ => []
theorem among_at {N : ℕ} (e : Fin n ↪ Fin N) (x : Runs n) (a : Fin n) : among e x (e a) = x a := e.injective.extend_apply _ _ _
theorem among_not {N : ℕ} (e : Fin n ↪ Fin N) (x : Runs n) {i : Fin N} (h : ¬ ∃ a, e a = i) : among e x i = [] := Function.extend_apply' _ _ _ h
theorem among_left {N : ℕ} (e : Fin n ↪ Fin N) {x : Runs n} (h : NotAll x) : NotAll (among e x) := by obtain ⟨i, hi⟩ := h; exact ⟨e i, by rwa [among_at]⟩

/-- **what is put in,** of the shares for any number of strips, and only where not everything cancels: it's found somewhere; what is done among the other strips isn't noticed at this one; and there is room, as much as one likes -/
structure Plain (s : ∀ n, Runs n → Fin n → ℝ) : Prop where
  one : ∀ n (x : Runs n), NotAll x → ∑ o, s n x o = 1
  elsewhere : ∀ n F c, NothingLost F → LeftAlone F c → ∀ x : Runs n, NotAll x → s n (allOf F x) c = s n x c
  room : ∀ n m, 2 ≤ n → ∃ N, ∃ e : Fin n ↪ Fin N, n + m ≤ N ∧ ∀ x : Runs n, NotAll x → ∀ c, s N (among e x) (e c) = s n x c

/-- each strip `a` times as it is, and `j` times as it is and crossed -/
def swell (n a j : ℕ) : List (Doing n) := List.replicate a ⟨1, fun _ => 0⟩ ++ crossed n j
theorem swell_does (a j : ℕ) (v : Fin n → ℂ) (i : Fin n) : sums (swell n a j) v i = a * v i := by
  have : ((crossed n j).map fun P => I ^ P.steps i * v (P.src i)).sum = 0 := by
    induction j with
    | zero => simp [crossed]
    | succ j ih => rw [crossed_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]; simp
  simp only [swell, sums, List.map_append, List.sum_append, this]; simp
theorem swell_stays {a j : ℕ} : ∀ P ∈ swell n a j, P.src = 1 := by
  intro P hP; simp only [swell, List.mem_append, List.mem_replicate] at hP
  rcases hP with ⟨_, rfl⟩ | hP
  · rfl
  · exact Back.padding_stays (j := j) P (by simp only [Back.padding, List.mem_cons]; exact .inr (.inr hP))
theorem swell_long (a j : ℕ) (x : Runs n) (i : Fin n) : (allOf (swell n a j) x i).length = (a + 2 * j) * (x i).length := by
  have : ((crossed n j).map fun P => (x (P.src i)).length).sum = 2 * j * (x i).length := by
    induction j with
    | zero => simp [crossed]
    | succ j ih => rw [crossed_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]; simp; ring
  rw [moments_of, swell, List.map_append, List.sum_append, this]; simp; ring
theorem swell_lossless {a j : ℕ} (a0 : 0 < a) : NothingLost (swell n a j) :=
  lossless_by (A := fun i t => if i = t then (a : ℂ) else 0) (N := a * a) (fun v i => by rw [swell_does]; simp) (Nat.mul_pos a0 a0) fun b c => by
    by_cases bc : b = c
    · subst bc; rw [if_pos rfl, Finset.sum_eq_single b (fun s _ sb => by simp [sb]) (by simp)]; simp
    · rw [if_neg bc]; refine Finset.sum_eq_zero fun s _ => ?_
      by_cases sb : s = b
      · subst sb; simp [bc]
      · simp [sb]

theorem as_sum (l : List (Bool × Bool)) : ∃ z : G, comesTo l = (1 + I) * num z := ⟨⟨_, _⟩, by rw [by_counts]; rfl⟩

/-- a sum over a set of places that has every place of the run but `c` in it -/
theorem over_places {N : ℕ} {A : Type*} [AddCommMonoid A] (e : Fin n ↪ Fin N) (c : Fin n) {K : Finset (Fin N)} (cK : e c ∉ K) (f : Fin N → A) (f1 : ∀ i, (¬ ∃ a, e a = i) → f i = 0) (f2 : ∀ i, i ∉ K → i ≠ e c → f i = 0) :
    ∑ i ∈ K, f i = ∑ a ∈ Finset.univ.erase c, f (e a) := by
  have a : ∑ i ∈ K, f i = ∑ i ∈ Finset.univ.erase (e c), f i := Finset.sum_subset (fun i hi => Finset.mem_erase.2 ⟨fun h => cK (h ▸ hi), Finset.mem_univ i⟩) fun i hi hK => f2 i hK (Finset.ne_of_mem_erase hi)
  have b : ∑ i ∈ (Finset.univ.erase c).map e, f i = ∑ i ∈ Finset.univ.erase (e c), f i := by
    refine Finset.sum_subset (fun i hi => ?_) fun i hi hm => f1 i ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase ha (e.injective h), Finset.mem_univ _⟩
    · rintro ⟨a, rfl⟩
      exact hm (Finset.mem_map.2 ⟨a, Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase hi (by rw [h]), Finset.mem_univ a⟩, rfl⟩)
  rw [a, ← b, Finset.sum_map]

namespace Plain
variable {s : ∀ n, Runs n → Fin n → ℝ} (h : Plain s)
include h

/-- **At `c` only the sums and the numbers of moments of the others can show.** Let two runs have the same at `c`, and at every other strip the same sum and as many moments, and let some other strip come to something. Then `c` is found as often in the one as in the other -/
theorem at_this_one {x y : Runs n} {c : Fin n} (xc : x c = y c) (same : ∀ i, i ≠ c → comesTo (x i) = comesTo (y i) ∧ (x i).length = (y i).length) (some' : ∃ i, i ≠ c ∧ comesTo (x i) ≠ 0) : s n x c = s n y c := by
  classical
  choose z hz using fun i => as_sum (x i)
  obtain ⟨a, ac, a0⟩ := some'
  obtain ⟨kap, hk⟩ : ∃ k : ℕ, (k : ℤ) = ∑ i ∈ Finset.univ.erase c, sq (z i) := ⟨(∑ i ∈ Finset.univ.erase c, sq (z i)).toNat, Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg' _)⟩
  obtain ⟨Lam, hL⟩ : ∃ L : ℕ, L = ∑ i ∈ Finset.univ.erase c, (x i).length := ⟨_, rfl⟩
  have za : 0 < sq (z a) := by
    refine lt_of_le_of_ne (sq_nonneg' _) fun e => a0 ?_
    have t : normSq (num (z a)) = 0 := by rw [normSq_num, ← e]; simp
    rw [hz a, normSq_eq_zero.1 t, mul_zero]
  have kap0 : 0 < kap := by
    have := Finset.single_le_sum (f := fun i => sq (z i)) (fun i _ => sq_nonneg' _) (Finset.mem_erase.2 ⟨ac, Finset.mem_univ a⟩)
    have : (0 : ℤ) < kap := by rw [hk]; exact lt_of_lt_of_le za this
    omega
  have len1 : ∀ i, i ≠ c → (x i).length ≤ Lam := fun i ic => by rw [hL]; exact Finset.single_le_sum (f := fun i => (x i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨ic, Finset.mem_univ i⟩)
  have Lam0 : 0 < Lam := lt_of_lt_of_le (List.length_pos_iff.2 fun e => a0 (by rw [e]; simp [comesTo])) (len1 a ac)
  -- as many places as are needed
  obtain ⟨N, e, big, room⟩ := h.room n (4 * Lam * Lam * kap) (by have := a.isLt; have := c.isLt; by_contra q; exact ac (Fin.ext (by omega)))
  have card_supp : ((Finset.univ.erase c).filter fun i => x i ≠ []).card ≤ Lam := by
    rw [Finset.card_eq_sum_ones, hL]
    calc ∑ i ∈ (Finset.univ.erase c).filter fun i => x i ≠ [], 1 ≤ ∑ i ∈ (Finset.univ.erase c).filter fun i => x i ≠ [], (x i).length := Finset.sum_le_sum fun i hi => List.length_pos_iff.2 (Finset.mem_filter.1 hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  obtain ⟨K, K1, K2, K3⟩ := Finset.exists_subsuperset_card_eq (s := ((Finset.univ.erase c).filter fun i => x i ≠ []).map e) (t := Finset.univ.erase (e c)) (n := 4 * Lam * Lam * kap)
    (fun i hi => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_erase.2 ⟨fun q => Finset.ne_of_mem_erase (Finset.mem_filter.1 hb).1 (e.injective q), Finset.mem_univ _⟩)
    (by rw [Finset.card_map]; exact card_supp.trans (by nlinarith [Nat.mul_pos Lam0 kap0]))
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; have := Fin.pos c; omega)
  have cK : e c ∉ K := fun q => (Finset.mem_erase.1 (K2 q)).1 rfl
  have Kpos : K.Nonempty := Finset.card_pos.1 (by rw [K3]; positivity)
  obtain ⟨F, hF⟩ : ∃ F, F = swell N (2 * Lam) (Lam * (2 * kap - 1)) := ⟨_, rfl⟩
  have amount : 2 * Lam + 2 * (Lam * (2 * kap - 1)) = 4 * Lam * kap := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero kap0.ne'
    rw [show 2 * k.succ - 1 = 2 * k + 1 by omega]; simp only [Nat.succ_eq_add_one]; ring
  -- what holds for either of the two runs
  have each : ∀ x' : Runs n, NotAll x' → (∀ i, i ≠ c → comesTo (x i) = comesTo (x' i) ∧ (x i).length = (x' i).length) → x' c = x c → s n x' c = s N (besideSingles (allOf F (among e x) (e c)) (e c) K) (e c) := fun x' x0' same' xc' => by
    have lost : NothingLost F := by rw [hF]; exact swell_lossless (by omega)
    have alone : ∀ i, LeftAlone F i := fun i P hP => by rw [hF] at hP; rw [swell_stays P hP]; rfl
    have X0 := among_left e x0'
    rw [← room x' x0' c, ← h.elsewhere N F (e c) lost (alone _) _ X0]
    have cc : allOf F (among e x) (e c) = allOf F (among e x') (e c) := by
      unfold allOf; refine List.flatMap_congr fun P hP => ?_
      rw [show P.src = 1 from by rw [hF] at hP; exact swell_stays P hP]
      simp only [Equiv.Perm.coe_one, id, among_at, xc']
    rw [cc]
    let zz : Fin N → G := fun i => ((2 * Lam : ℕ) : G) * Function.extend e z (fun _ => 0) i
    have nz : ∀ b, x b = [] → z b = 0 := fun b hb => by
      have := hz b; rw [hb] at this
      have t : num (z b) = num 0 := by
        rw [num_zero]; have q : (1 + I) * num (z b) = 0 := by rw [← this]; simp [comesTo]
        exact (mul_eq_zero.1 q).resolve_left one_I
      exact num_inj t
    refine beside_singles (h.elsewhere N) cK Kpos zz (fun i hi => ?_) (fun i iK ic => ?_) ?_ ?_
    · rw [comesTo_allOf, hF, swell_does]
      have ic : i ≠ e c := fun q => cK (q ▸ hi)
      by_cases hb : ∃ b, e b = i
      · obtain ⟨b, rfl⟩ := hb
        rw [among_at, ← (same' b fun q => ic (by rw [q])).1, hz b]
        simp only [zz, e.injective.extend_apply, num_mul, num_nat]; ring
      · rw [among_not e x' hb]; simp only [zz, Function.extend_apply' _ _ _ hb, mul_zero, num_zero]; simp [comesTo]
    · refine List.length_eq_zero_iff.1 ?_
      rw [hF, swell_long]
      by_cases hb : ∃ b, e b = i
      · obtain ⟨b, rfl⟩ := hb
        have bc : b ≠ c := fun q => ic (by rw [q])
        have : x b = [] := by_contra fun q => iK (K1 (Finset.mem_map.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨bc, Finset.mem_univ b⟩, q⟩, rfl⟩))
        rw [among_at, ← (same' b bc).2, this]; simp
      · rw [among_not e x' hb]; simp
    · simp only [hF, swell_long]
      rw [← Finset.mul_sum, over_places e c cK (fun i => (among e x' i).length) (fun i hi => by simp only [among_not e x' hi, List.length_nil]) fun i iK ic => ?_]
      · simp only [among_at]
        rw [Finset.sum_congr rfl fun b hb => (same' b (Finset.ne_of_mem_erase hb)).2.symm, ← hL, amount, K3]; ring
      · by_cases hb : ∃ b, e b = i
        · obtain ⟨b, rfl⟩ := hb
          have bc : b ≠ c := fun q => ic (by rw [q])
          have : x b = [] := by_contra fun q => iK (K1 (Finset.mem_map.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨bc, Finset.mem_univ b⟩, q⟩, rfl⟩))
          rw [among_at, ← (same' b bc).2, this]; rfl
        · rw [among_not e x' hb]; rfl
    · have sm : ∀ i, sq (zz i) = (2 * Lam : ℕ) * (2 * Lam : ℕ) * sq (Function.extend e z (fun _ => 0) i) := fun i => by simp only [zz, sq]; simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      simp only [sm]
      rw [← Finset.mul_sum, over_places e c cK (fun i => sq (Function.extend e z (fun _ => 0) i)) (fun i hi => by simp only [Function.extend_apply' _ _ _ hi]; simp [sq]) fun i iK ic => ?_]
      · simp only [e.injective.extend_apply]; rw [← hk, K3]; push_cast; ring
      · by_cases hb : ∃ b, e b = i
        · obtain ⟨b, rfl⟩ := hb
          have bc : b ≠ c := fun q => ic (by rw [q])
          have : x b = [] := by_contra fun q => iK (K1 (Finset.mem_map.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨bc, Finset.mem_univ b⟩, q⟩, rfl⟩))
          simp only [e.injective.extend_apply, nz b this]; simp [sq]
        · simp only [Function.extend_apply' _ _ _ hb]; simp [sq]
  rw [each x ⟨a, a0⟩ (fun _ _ => ⟨rfl, rfl⟩) rfl, each y ⟨a, by rwa [← (same a ac).1]⟩ same xc.symm]

/-- two runs that differ at one strip, and have there the same sum and as many moments; three strips or more -/
theorem at_one_strip (three : 3 ≤ n) {x y : Runs n} (x0 : NotAll x) {b : Fin n} (same : ∀ i, i ≠ b → x i = y i) (sb : comesTo (x b) = comesTo (y b) ∧ (x b).length = (y b).length) : s n x = s n y := by
  have all : ∀ i, comesTo (x i) = comesTo (y i) ∧ (x i).length = (y i).length := fun i => by
    by_cases ib : i = b
    · subst ib; exact sb
    · rw [same i ib]; exact ⟨rfl, rfl⟩
  have y0 : NotAll y := by obtain ⟨i, hi⟩ := x0; exact ⟨i, by rwa [← (all i).1]⟩
  -- it's enough that all but one agree
  have but_one : ∀ d, (∀ c, c ≠ d → s n x c = s n y c) → s n x = s n y := fun d hd => by
    funext c
    by_cases cd : c = d
    · subst cd
      have e := (h.one n x x0).trans (h.one n y y0).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ (s n y) (Finset.mem_univ c), Finset.sum_congr rfl fun i hi => hd i (Finset.ne_of_mem_erase hi)] at e
      exact add_right_cancel e
    · exact hd c cd
  obtain ⟨a, ha⟩ := id x0
  by_cases ab : a = b
  · subst ab; exact but_one a fun c ca => h.at_this_one (same c ca) (fun i _ => all i) ⟨a, Ne.symm ca, ha⟩
  by_cases more : ∃ i, i ≠ a ∧ comesTo (x i) ≠ 0
  · obtain ⟨i, ia, hi⟩ := more
    refine but_one b fun c cb => h.at_this_one (same c cb) (fun i _ => all i) ?_
    by_cases ca : c = a
    · exact ⟨i, by rw [ca]; exact ia, hi⟩
    · exact ⟨a, Ne.symm ca, ha⟩
  push Not at more
  -- only `a` comes to something, and it isn't `b`: share it with a third strip, and look at `b`
  obtain ⟨d, ad, bd⟩ := one_more three a b
  have at_b : s n x b = s n y b := by
    have lost := Back.splitter_lossless a d
    have alone : LeftAlone (Back.splitter a d) b := fun P hP => by
      simp only [Back.splitter, List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ab) bd
    have at' : ∀ (z : Runs n) i, allOf (Back.splitter a d) z i = z i ++ (z (Equiv.swap a d i)).map turn := fun z i => by simp [allOf, Back.splitter]
    have swb : Equiv.swap a d b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm ab) bd
    have X0 := still_there lost x0; have Y0 := still_there lost y0
    have rowb : comesTo (allOf (Back.splitter a d) x b) = comesTo (allOf (Back.splitter a d) y b) ∧ (allOf (Back.splitter a d) x b).length = (allOf (Back.splitter a d) y b).length := by
      rw [at', at', swb, comesTo_two, comesTo_two, comesTo_turned, comesTo_turned, sb.1]; simp [sb.2]
    have rows : ∀ i, i ≠ b → allOf (Back.splitter a d) x i = allOf (Back.splitter a d) y i := fun i ib => by
      rw [at', at', same i ib, same _ fun q => ib (by rw [← swb] at q; exact (Equiv.swap a d).injective q)]
    have rows' : ∀ i, comesTo (allOf (Back.splitter a d) x i) = comesTo (allOf (Back.splitter a d) y i) ∧ (allOf (Back.splitter a d) x i).length = (allOf (Back.splitter a d) y i).length := fun i => by
      by_cases ib : i = b
      · subst ib; exact rowb
      · rw [rows i ib]; exact ⟨rfl, rfl⟩
    -- now two strips besides `b` come to something
    rw [← h.elsewhere n _ b lost alone x x0, ← h.elsewhere n _ b lost alone y y0]
    have others : ∀ c, c ≠ b → s n (allOf (Back.splitter a d) x) c = s n (allOf (Back.splitter a d) y) c := fun c cb => by
      refine h.at_this_one (rows c cb) (fun i _ => rows' i) ?_
      have ra : comesTo (allOf (Back.splitter a d) x a) = comesTo (x a) := by rw [at', Equiv.swap_apply_left, comesTo_two, comesTo_turned, more d (Ne.symm ad), mul_zero, add_zero]
      have rd : comesTo (allOf (Back.splitter a d) x d) = I * comesTo (x a) := by rw [at', Equiv.swap_apply_right, comesTo_two, comesTo_turned, more d (Ne.symm ad), zero_add]
      by_cases ca : c = a
      · exact ⟨d, by rw [ca]; exact Ne.symm ad, by rw [rd]; exact mul_ne_zero I_ne_zero ha⟩
      · exact ⟨a, Ne.symm ca, by rwa [ra]⟩
    have e := (h.one n _ X0).trans (h.one n _ Y0).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ (s n (allOf (Back.splitter a d) y)) (Finset.mem_univ b), Finset.sum_congr rfl fun i hi => others i (Finset.ne_of_mem_erase hi)] at e
    exact add_right_cancel e
  refine but_one a fun c ca => ?_
  by_cases cb : c = b
  · subst cb; exact at_b
  · exact h.at_this_one (same c cb) (fun i _ => all i) ⟨a, Ne.symm ca, ha⟩

/-- three strips or more -/
theorem for_three (three : 3 ≤ n) {x y : Runs n} (x0 : NotAll x) (same : ∀ i, comesTo (x i) = comesTo (y i) ∧ (x i).length = (y i).length) : s n x = s n y := by
  classical
  have some_of : ∀ S : Finset (Fin n), s n (fun i => if i ∈ S then y i else x i) = s n x := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert b S bS ih =>
      rw [← ih]; symm
      have l : NotAll fun i => if i ∈ S then y i else x i := by
        obtain ⟨i, hi⟩ := x0; refine ⟨i, ?_⟩; simp only; split_ifs
        · rwa [← (same i).1]
        · exact hi
      refine h.at_one_strip three l (b := b) (fun i ib => ?_) ?_
      · simp [Finset.mem_insert, ib]
      · simp only [if_neg bS, Finset.mem_insert_self, if_true]; exact same b
  have := some_of Finset.univ; simpa using this.symm

/-- with one strip there is nothing to show -/
theorem at_most_one (lt : n < 2) {x y : Runs n} (x0 : NotAll x) (y0 : NotAll y) : s n x = s n y := by
  funext c
  have sub : ∀ f : Fin n → ℝ, ∑ o, f o = f c := fun f => Finset.sum_eq_single c (fun o _ oc => absurd (Fin.ext (by have := o.isLt; have := c.isLt; omega)) oc) (by simp)
  rw [← sub (s n x), ← sub (s n y), h.one n x x0, h.one n y y0]

/-- **How often it's found at each strip goes by what each strip comes to and by how many moments it has had, and by nothing else.** For any number of strips -/
theorem by_sum_and_number {x y : Runs n} (x0 : NotAll x) (same : ∀ i, comesTo (x i) = comesTo (y i) ∧ (x i).length = (y i).length) : s n x = s n y := by
  have y0 : NotAll y := by obtain ⟨i, hi⟩ := x0; exact ⟨i, by rwa [← (same i).1]⟩
  rcases Nat.lt_or_ge n 2 with lt | two'
  · exact h.at_most_one lt x0 y0
  obtain ⟨N, e, big, room⟩ := h.room n 3 two'
  funext c
  rw [← room x x0, ← room y y0]
  refine congrFun (h.for_three (by omega) (among_left e x0) fun i => ?_) (e c)
  by_cases hb : ∃ b, e b = i
  · obtain ⟨b, rfl⟩ := hb; rw [among_at, among_at]; exact same b
  · rw [among_not e x hb, among_not e y hb]; exact ⟨rfl, rfl⟩

/-- **The order of the moments is nothing** -/
theorem the_order_is_nothing {x y : Runs n} (x0 : NotAll x) (p : ∀ i, (x i).Perm (y i)) : s n x = s n y :=
  h.by_sum_and_number x0 fun i => ⟨((p i).map val).sum_eq, (p i).length_eq⟩

/-- **Nor does it show which two sides came together.** Let the first sides be the same up to their order, and the second sides too -/
theorem the_two_sides_are_nothing {x y : Runs n} (x0 : NotAll x) (p : ∀ i, ((x i).map Prod.fst).Perm ((y i).map Prod.fst)) (q : ∀ i, ((x i).map Prod.snd).Perm ((y i).map Prod.snd)) : s n x = s n y := by
  have parts : ∀ l : List (Bool × Bool), comesTo l = ((l.map Prod.fst).map fun b => if b then (1 : ℂ) else -1).sum + ((l.map Prod.snd).map fun b => if b then (1 : ℂ) else -1).sum * I := fun l => by
    induction l with
    | nil => simp [comesTo]
    | cons m l ih =>
      have c : comesTo (m :: l) = val m + comesTo l := by simp [comesTo]
      obtain ⟨u, v⟩ := m
      rw [c, ih]; cases u <;> cases v <;> simp [val] <;> ring
  refine h.by_sum_and_number x0 fun i => ⟨?_, by simpa using (p i).length_eq⟩
  rw [parts, parts (y i), ((p i).map _).sum_eq, ((q i).map _).sum_eq]

/-! ## 6. With the mirror, the squares, for any number of strips -/

/-- the rules of `PassedThereAndBack`, with nothing put in of the order -/
theorem found (n : ℕ) : Back.Found (s n) := ⟨fun _ _ x0 p => h.the_order_is_nothing x0 p, h.one n, h.elsewhere n⟩

/-- **The squares, with nothing said of the order, of the two sides, or of rounds.** Besides `Plain`: it's never found where it has had no moment, and with four strips or more some mirror, passed there and back, is as if it hadn't been passed. It holds for two strips and three as well -/
theorem the_squares (nothing : ∀ n (x : Runs n) i, NotAll x → x i = [] → s n x i = 0) (mirror : ∀ n, 4 ≤ n → ∃ d e : Fin n, d ≠ e ∧ Back.ThereAndBack (s n) d e) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s n x c = shares x c := by
  have four : ∀ {N : ℕ}, 4 ≤ N → ∀ {X : Runs N}, NotAll X → ∀ i, s N X i = shares X i := fun {N} hN {X} hX i => by
    obtain ⟨d, e, de, tb⟩ := mirror N hN
    exact Back.the_squares_from (h.found N) (nothing N) (fun Y j hY => (h.found N).a_round_leaves_nothing (by omega) de tb hY j) hN hX i
  rcases Nat.lt_or_ge n 2 with lt | two'
  · have sub : ∀ f : Fin n → ℝ, ∑ o, f o = f c := fun f => Finset.sum_eq_single c (fun o _ oc => absurd (Fin.ext (by have := o.isLt; have := c.isLt; omega)) oc) (by simp)
    rw [← sub (s n x), ← sub (shares x), h.one n x x0, Back.squares_found.one x x0]
  obtain ⟨N, e, big, room⟩ := h.room n 4 two'
  rw [← room x x0, four (by omega) (among_left e x0)]
  unfold shares; rw [among_at]; congr 1
  have : ∑ i ∈ Finset.univ.map e, normSq (comesTo (among e x i)) = ∑ i, normSq (comesTo (among e x i)) := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [among_not e x fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)]; simp [comesTo]
  rw [← this, Finset.sum_map]; simp only [among_at]
end Plain

/-! ## 7. The room -/

/-- if a run beside an idle marker shows at each strip what it shows without it, there is room: put one marker after another -/
theorem room_from_markers {s : ∀ n, Runs n → Fin n → ℝ} (idle : ∀ n, 2 ≤ n → ∀ x : Runs n, NotAll x → ∀ c, s (n * 2) (beside (b := 2) 0 x) (two c 0) = s n x c) (n m : ℕ) (n2 : 2 ≤ n) :
    ∃ N, ∃ e : Fin n ↪ Fin N, n + m ≤ N ∧ ∀ x : Runs n, NotAll x → ∀ c, s N (among e x) (e c) = s n x c := by
  induction m with
  | zero => exact ⟨n, Function.Embedding.refl _, le_rfl, fun x _ c => by
      have : among (Function.Embedding.refl (Fin n)) x = x := funext fun i => among_at (Function.Embedding.refl (Fin n)) x i
      rw [this]; rfl⟩
  | succ m ih =>
    obtain ⟨N, e, big, room⟩ := ih
    obtain ⟨f, hf⟩ : ∃ f : Fin N ↪ Fin (N * 2), ∀ a, f a = two a 0 := ⟨⟨fun a => two a 0, fun a b q => by simpa using congrArg (firstOf (a := N) (b := 2)) q⟩, fun _ => rfl⟩
    refine ⟨N * 2, e.trans f, by omega, fun x x0 c => ?_⟩
    have ef : ∀ b, (e.trans f) b = two (e b) 0 := fun b => hf _
    have : among (e.trans f) x = beside (b := 2) 0 (among e x) := by
      funext i
      obtain ⟨a, j, rfl⟩ : ∃ a j, i = two (a := N) (b := 2) a j := ⟨_, _, (two_of i).symm⟩
      by_cases j0 : j = 0
      · subst j0
        by_cases hb : ∃ b, e b = a
        · obtain ⟨b, rfl⟩ := hb
          rw [← ef, among_at, ef]; simp [beside, among_at]
        · rw [among_not (e.trans f) x fun ⟨b, hb'⟩ => hb ⟨b, by rw [ef] at hb'; simpa using congrArg (firstOf (a := N) (b := 2)) hb'⟩]; simp [beside, among_not e x hb]
      · rw [among_not (e.trans f) x fun ⟨b, hb'⟩ => j0 (by rw [ef] at hb'; simpa using (congrArg (secondOf (a := N) (b := 2)) hb').symm)]; simp [beside, j0]
    rw [this, ef]; exact (idle N (by omega) _ (among_left e x0) (e c)).trans (room x x0 c)

/-- **from the two sentences said of two occupants,** *Apart* and *Noted*, with the marked one taken as a system again: what is put in here follows, if an idle marker changes nothing -/
theorem plain_from_two {s : ∀ n, Runs n → Fin n → ℝ} (one : ∀ n (x : Runs n), NotAll x → ∑ o, s n x o = 1) (apart : ∀ n, ApartW (a := n) (b := 2) (s (n * 2))) (noted : ∀ n, NotedW (s n) (s (n * 2)))
    (idle : ∀ n, 2 ≤ n → ∀ x : Runs n, NotAll x → ∀ c, s (n * 2) (beside (b := 2) 0 x) (two c 0) = s n x c) : Plain s :=
  ⟨one, fun n F c lost hc _ x0 => elsewhere_where_left (apart n) (noted n) F c lost hc x0, room_from_markers idle⟩

/-- the squares have all that is put in here -/
theorem the_squares_are_plain : Plain fun n => shares (n := n) := by
  refine ⟨fun n x x0 => Back.squares_found.one x x0, fun n F c lost hc x x0 => Back.squares_found.elsewhere F c lost hc x x0, fun n m _ => ⟨n + m, Fin.castAddEmb m, le_rfl, fun x x0 c => ?_⟩⟩
  unfold shares; rw [among_at]; congr 1
  have : ∑ i ∈ Finset.univ.map (Fin.castAddEmb m), normSq (comesTo (among (Fin.castAddEmb m) x i)) = ∑ i, normSq (comesTo (among (Fin.castAddEmb m) x i)) := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [among_not _ x fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)]; simp [comesTo]
  rw [← this, Finset.sum_map]; simp only [among_at]

/-- **and so has the rule that goes partly by the squares and partly by the number of moments.** So a mirror, or a round, is still needed for the squares -/
theorem the_mixed_rule_is_plain (u : ℝ) : Plain fun n => Back.partly (n := n) u := by
  refine ⟨fun n x x0 => (Back.partly_found u).1.one x x0, fun n F c lost hc x x0 => (Back.partly_found u).1.elsewhere F c lost hc x x0, fun n m _ => ⟨n + m, Fin.castAddEmb m, le_rfl, fun x x0 c => ?_⟩⟩
  have t : ∀ i, i ∉ Finset.univ.map (Fin.castAddEmb m) → among (Fin.castAddEmb m) x i = [] := fun i hi => among_not _ x fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)
  have a : ∑ i ∈ Finset.univ.map (Fin.castAddEmb m), normSq (comesTo (among (Fin.castAddEmb m) x i)) = ∑ i, normSq (comesTo (among (Fin.castAddEmb m) x i)) := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [t i hi]; simp [comesTo]
  have b : ∑ i ∈ Finset.univ.map (Fin.castAddEmb m), (among (Fin.castAddEmb m) x i).length = ∑ i, (among (Fin.castAddEmb m) x i).length := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [t i hi]; rfl
  unfold Back.partly shares balls; rw [← a, ← b, Finset.sum_map, Finset.sum_map]; simp only [among_at]

end Minimal.Stages.Own.Two.Order
#print axioms Minimal.Stages.Own.Two.Order.beside_singles
#print axioms Minimal.Stages.Own.Two.Order.Plain.at_this_one
#print axioms Minimal.Stages.Own.Two.Order.Plain.by_sum_and_number
#print axioms Minimal.Stages.Own.Two.Order.Plain.the_order_is_nothing
#print axioms Minimal.Stages.Own.Two.Order.Plain.the_two_sides_are_nothing
#print axioms Minimal.Stages.Own.Two.Order.Plain.the_squares
#print axioms Minimal.Stages.Own.Two.Order.room_from_markers
#print axioms Minimal.Stages.Own.Two.Order.plain_from_two
#print axioms Minimal.Stages.Own.Two.Order.the_squares_are_plain
#print axioms Minimal.Stages.Own.Two.Order.the_mixed_rule_is_plain
