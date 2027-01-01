/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TwoToOne

/-!
**None of the four conditions of `FromTheSums.lean` can be omitted.** For each there is a rule for where the system is found that violates it and satisfies the other three.

1. `mixed a b`: every strip has the share `(1 - a/b) * (its moments / all moments) + (a/b) * (its square / all squares)`. These are the shares (S9.4) of the article for the visibility `a/b`. They satisfy three of the conditions for every visibility (`three_for_every_visibility`), and the first exactly if the visibility is one (`first_iff_one`).
2. Equal shares for all strips with a nonzero amplitude violate only the third (`evenly_has_three`).
3. A rule by which the first strip is always found violates only the second (`first_strip_has_three`).
4. Equal division below four strips, and the squares from four on, violate only the fourth (`small_has_three`).

`Weights` gives, for whole-number weights, a periodic series of results with these frequencies.
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.Needed
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Order (among among_left among_at among_not)
open Minimal.Stages.Own.Plain (ComesBack)
open Complex
variable {n : ℕ}

/-! ## 1. A world with given whole-number weights -/

/-- whole-number weights for every run, not all zero where something is left -/
structure Weights where
  of : ∀ {n : ℕ}, Runs n → Fin n → ℕ
  pos : ∀ {n : ℕ} (x : Runs n), NotAll x → 0 < ∑ i, of x i

namespace Weights
variable (k : Weights)

noncomputable def marks (x : Runs n) : Fin (∑ i, k.of x i) ≃ Σ i, Fin (k.of x i) := (Fintype.equivFinOfCardEq (by simp)).symm

/-- the strips in turn, each as many times as its weight, over and over -/
noncomputable def world : Often.World :=
  ⟨fun x hx j => (k.marks x ⟨j % ∑ i, k.of x i, Nat.mod_lt _ (k.pos x hx)⟩).1⟩

noncomputable def share (x : Runs n) (c : Fin n) : ℝ := k.of x c / ((∑ i, k.of x i : ℕ) : ℝ)

theorem ends (x : Runs n) (hx : NotAll x) (c : Fin n) :
    Tendsto (Often.part (k.world.found x hx) c) atTop (𝓝 (k.share x c)) := by
  have h := from_every_start (k.pos x hx) (fun j => k.world.found x hx j = c)
    (fun r => if (k.marks x r).1 = c then 1 else 0) fun r => by
      have e : ∀ b : ℕ, k.world.found x hx (r + (∑ i, k.of x i) * b) = (k.marks x r).1 := fun b => by
        show (k.marks x ⟨_ % _, _⟩).1 = _
        congr 2; exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt r.2))
      simp only [e]; exact far_always _
  have count : (∑ r, if (k.marks x r).1 = c then (1 : ℝ) else 0) = k.of x c := by
    rw [Equiv.sum_comp (k.marks x) fun s => if s.1 = c then (1 : ℝ) else 0, Fintype.sum_sigma,
      Finset.sum_eq_single c (fun i _ e => by simp [e]) (by simp)]; simp
  rw [count] at h; exact h

/-- two strips are found equally often exactly if their shares are equal -/
theorem as_often {m : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n) (y : Runs m) (hy : NotAll y) (d : Fin m) :
    AsOften (Often.part (k.world.found x hx) c) (Often.part (k.world.found y hy) d) ↔ k.share x c = k.share y d := by
  constructor
  · intro h
    have t := (k.ends x hx c).sub (k.ends y hy d)
    exact sub_eq_zero.1 (tendsto_nhds_unique t h)
  · intro h; exact both_to (k.ends x hx c) (by rw [h]; exact k.ends y hy d)

end Weights

/-! ## 2. The visibility -/

theorem some_moment {x : Runs n} (hx : NotAll x) : 0 < ∑ i, (x i).length := by
  obtain ⟨a, ha⟩ := hx
  have : 0 < (x a).length := List.length_pos_iff.2 fun e => ha (by rw [e]; simp [comesTo])
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => (x i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

/-- the weights for the visibility `a / b` -/
def mixed (a b : ℕ) (h : a ≤ b) (b0 : 0 < b) : Weights where
  of x c := (b - a) * ((x c).length * ∑ i, heft (x i)) + a * (heft (x c) * ∑ i, (x i).length)
  pos x hx := by
    have L := some_moment hx
    have T := turns_pos hx
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    rcases Nat.eq_zero_or_pos a with e | p
    · subst e; simpa using ⟨b0, L, T⟩
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos p (Nat.mul_pos T L)) (Nat.le_add_left _ _)

theorem mixed_share (a b : ℕ) (h : a ≤ b) (b0 : 0 < b) (x : Runs n) (hx : NotAll x) (c : Fin n) :
    (mixed a b h b0).share x c =
      (1 - (a : ℝ) / b) * ((x c).length / ((∑ i, (x i).length : ℕ) : ℝ)) + (a : ℝ) / b * shares x c := by
  have L : ((∑ i, (x i).length : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (some_moment hx).ne'
  have T : ((∑ i, heft (x i) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (turns_pos hx).ne'
  have B : (b : ℝ) ≠ 0 := by exact_mod_cast b0.ne'
  have tot : (∑ i, (mixed a b h b0).of x i) = b * ((∑ i, (x i).length) * ∑ i, heft (x i)) := by
    show ∑ i, ((b - a) * ((x i).length * ∑ i, heft (x i)) + a * (heft (x i) * ∑ i, (x i).length)) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      Nat.mul_comm (∑ i, heft (x i)), ← Nat.add_mul, Nat.sub_add_cancel h]
  rw [Weights.share, tot, shares_heft]
  show (((b - a) * ((x c).length * ∑ i, heft (x i)) + a * (heft (x c) * ∑ i, (x i).length) : ℕ) : ℝ) / _ = _
  push_cast [Nat.cast_sub h] at L T ⊢
  field_simp

theorem born_clock : AmongTheOthers clock ∧ FourOrMore.Pad clock :=
  let t := the_four_from_the_weights (W := clock) fun x hx c => clock_ends x hx c
  ⟨t.2.2.1, t.2.2.2⟩

/-- the squares are the same after what is done without loss among the others -/
theorem squares_stay {F : List (Doing n)} {c : Fin n} (lost : ComesBack Plain.Alike F) (hc : LeftAlone F c) (four : 4 ≤ n)
    {x : Runs n} (hx : NotAll x) (hy : NotAll (allOf F x)) : shares (allOf F x) c = shares x c := by
  have h := born_clock.1 four F c lost hc x hx hy
  exact sub_eq_zero.1 (tendsto_nhds_unique ((clock_ends _ hy c).sub (clock_ends x hx c)) h)

/-- **The fraction of the moments does not change either,** with or without loss, since every process only permutes the strips -/
theorem parts_stay {F : List (Doing n)} {c : Fin n} (hc : LeftAlone F c) {x : Runs n} (hy : NotAll (allOf F x)) :
    ((allOf F x c).length : ℝ) / ((∑ i, (allOf F x i).length : ℕ) : ℝ) = (x c).length / ((∑ i, (x i).length : ℕ) : ℝ) := by
  have one : (allOf F x c).length = F.length * (x c).length := by
    rw [moments_of, List.map_congr_left (g := fun _ => (x c).length) fun P hP => by rw [hc P hP]]; simp
  have all : ∑ i, (allOf F x i).length = F.length * ∑ i, (x i).length := by
    simp only [moments_of]
    clear one hy hc
    induction F with
    | nil => simp
    | cons P F ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      rw [ih, Equiv.sum_comp P.src fun i => (x i).length]; ring
  have F0 : (F.length : ℝ) ≠ 0 := by
    intro e
    have : F.length = 0 := by exact_mod_cast e
    have p := some_moment hy
    rw [all, this, Nat.zero_mul] at p; exact absurd p (lt_irrefl 0)
  rw [one, all]; push_cast; exact mul_div_mul_left _ _ F0

theorem lengths_among {m : ℕ} (e : Fin n ↪ Fin m) (x : Runs n) : ∑ i, (among e x i).length = ∑ i, (x i).length := by
  have t : ∑ i ∈ Finset.univ.map e, (among e x i).length = ∑ i, (among e x i).length :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [among_not e x fun ⟨a, ha⟩ => hi (by simp [← ha])]; rfl
  rw [← t, Finset.sum_map]; simp only [among_at]

theorem squares_among (e : Fin n ↪ Fin 4) (h : n < 4) (he : e = Fin.castLEEmb h.le) {x : Runs n} (hx : NotAll x) (c : Fin n) :
    shares (among e x) (e c) = shares x c := by
  subst he
  have t := born_clock.2 n h x hx c
  exact sub_eq_zero.1 (tendsto_nhds_unique ((clock_ends _ (among_left _ hx) _).sub (clock_ends x hx c)) t)

/-- **Three of the four conditions hold for every visibility.** -/
theorem three_for_every_visibility (a b : ℕ) (h : a ≤ b) (b0 : 0 < b) :
    Vacant (mixed a b h b0).world ∧ AmongTheOthers (mixed a b h b0).world ∧ FourOrMore.Pad (mixed a b h b0).world := by
  refine ⟨fun {n} x hx i e => ?_, fun {n} four F c lost hc x hx hy => ?_, fun n lt x hx c => ?_⟩
  · have t := (mixed a b h b0).ends x hx i
    rw [mixed_share a b h b0 x hx i, e] at t
    have z : shares x i = 0 := by unfold shares; rw [e]; simp [comesTo]
    simpa [z] using t
  · rw [Weights.as_often, mixed_share a b h b0 _ hy, mixed_share a b h b0 _ hx, squares_stay lost hc four hx hy, parts_stay hc hy]
  · show AsOften _ _
    rw [Weights.as_often, mixed_share a b h b0 _ (among_left _ hx), mixed_share a b h b0 _ hx,
      squares_among _ lt rfl hx, among_at, lengths_among]

/-- a run with two equal moments at the first strip, and two opposite ones at the second -/
def paired : Runs 2 := ![[(true, true)], [(true, true), (false, false)]]
/-- the same without the opposite ones -/
def single : Runs 2 := ![[(true, true)], []]

theorem same_sums : ∀ i, comesTo (paired i) = comesTo (single i) := by
  intro i; fin_cases i
  · rfl
  · simp [paired, single, comesTo, Simple.val]; ring

theorem single_left : NotAll single := ⟨0, by
  simp only [single, comesTo, Matrix.cons_val_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Simple.val]
  intro e; have := congrArg Complex.re e; simp at this⟩
theorem paired_left : NotAll paired := by obtain ⟨i, hi⟩ := single_left; exact ⟨i, by rwa [same_sums]⟩

/-- **The first condition holds exactly if the visibility is one.** -/
theorem first_iff_one (a b : ℕ) (h : a ≤ b) (b0 : 0 < b) : FixedByTheSums (mixed a b h b0).world ↔ a = b := by
  have B : (b : ℝ) ≠ 0 := by exact_mod_cast b0.ne'
  constructor
  · intro f
    have t := f paired single paired_left single_left same_sums 1
    rw [Weights.as_often, mixed_share a b h b0 _ paired_left, mixed_share a b h b0 _ single_left] at t
    have s : shares paired 1 = shares single 1 := by unfold shares; simp only [same_sums]
    rw [s] at t
    have p : ((paired 1).length : ℝ) / ((∑ i, (paired i).length : ℕ) : ℝ) = 2 / 3 := by
      rw [Fin.sum_univ_two]; simp [paired]
    have q : ((single 1).length : ℝ) / ((∑ i, (single i).length : ℕ) : ℝ) = 0 := by simp [single]
    rw [p, q] at t
    have : (a : ℝ) / b = 1 := by linarith
    rw [div_eq_one_iff_eq B] at this; exact_mod_cast this
  · rintro rfl n x y hx hy al c
    have e := al
    rw [Weights.as_often, mixed_share a a h b0 _ hx, mixed_share a a h b0 _ hy, div_self B]
    have s : shares x c = shares y c := by unfold shares; simp only [e]
    rw [s]; ring

/-- **For the visibility zero the two strips of `TwoToOne.lean` are found equally often,** although what is done among the other strips makes no difference. -/
theorem half_and_half : ∃ W : Often.World, Vacant W ∧ AmongTheOthers W ∧ FourOrMore.Pad W ∧ ¬ FixedByTheSums W ∧
    Tendsto (Often.part (W.found twoStrips twoStrips_left) 0) atTop (𝓝 (1 / 2)) ∧
      Tendsto (Often.part (W.found twoStrips twoStrips_left) 1) atTop (𝓝 (1 / 2)) := by
  obtain ⟨v, e, p⟩ := three_for_every_visibility 0 1 (Nat.zero_le _) one_pos
  have L : ((∑ i, (twoStrips i).length : ℕ) : ℝ) = 4 := by rw [Fin.sum_univ_two]; simp [twoStrips]
  refine ⟨_, v, e, p, fun f => absurd ((first_iff_one 0 1 (Nat.zero_le _) one_pos).1 f) (by norm_num), ?_, ?_⟩
  · have t := (mixed 0 1 (Nat.zero_le _) one_pos).ends twoStrips twoStrips_left 0
    rw [mixed_share 0 1 _ _ _ twoStrips_left, L] at t
    convert t using 2; simp [twoStrips]; norm_num
  · have t := (mixed 0 1 (Nat.zero_le _) one_pos).ends twoStrips twoStrips_left 1
    rw [mixed_share 0 1 _ _ _ twoStrips_left, L] at t
    convert t using 2; simp [twoStrips]; norm_num

/-! ## 3. The other three conditions -/

section Others
open Classical

/-- equal shares for all strips with a nonzero amplitude -/
noncomputable def even : Weights where
  of x c := if comesTo (x c) = 0 then 0 else 1
  pos x hx := by
    obtain ⟨a, ha⟩ := hx
    refine lt_of_lt_of_le (b := if comesTo (x a) = 0 then 0 else 1) (by rw [if_neg ha]; exact one_pos) ?_
    exact Finset.single_le_sum (f := fun i => if comesTo (x i) = 0 then 0 else 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

theorem fixed_of (k : Weights) (h : ∀ {n : ℕ} (x y : Runs n), (∀ i, comesTo (x i) = comesTo (y i)) → k.of x = k.of y) :
    FixedByTheSums k.world := fun x y hx hy al c => by
  rw [Weights.as_often, Weights.share, Weights.share, h x y (al)]

theorem vacant_of (k : Weights) (h : ∀ {n : ℕ} (x : Runs n) i, x i = [] → k.of x i = 0) : Vacant k.world := fun x hx i e => by
  have t := k.ends x hx i
  rwa [Weights.share, h x i e, Nat.cast_zero, zero_div] at t

theorem sum_among {m : ℕ} (e : Fin n ↪ Fin m) (x : Runs n) (w : List (Bool × Bool) → ℕ) (w0 : w [] = 0) :
    ∑ i, w (among e x i) = ∑ i, w (x i) := by
  have t : ∑ i ∈ Finset.univ.map e, w (among e x i) = ∑ i, w (among e x i) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [among_not e x fun ⟨a, ha⟩ => hi (by simp [← ha])]; exact w0
  rw [← t, Finset.sum_map]; simp only [among_at]

theorem even_pad : FourOrMore.Pad even.world := fun n lt x hx c => by
  show AsOften _ _
  rw [Weights.as_often]
  have s := sum_among (Fin.castLEEmb lt.le) x (fun l => if comesTo l = 0 then 0 else 1) (by simp [comesTo])
  unfold Weights.share even
  simp only [s, among_at]

/-- **Equal division satisfies all but the third.** -/
theorem evenly_has_three : FixedByTheSums even.world ∧ Vacant even.world ∧ FourOrMore.Pad even.world ∧ ¬ AmongTheOthers even.world := by
  have f : FixedByTheSums even.world := fixed_of _ fun x y h => by funext c; simp only [even, h c]
  have v : Vacant even.world := vacant_of _ fun x i e => by simp [even, e, comesTo]
  refine ⟨f, v, even_pad, fun e => not_equal_split f v e even_pad ?_⟩
  have t := even.ends twoStrips twoStrips_left 0
  have a : comesTo (twoStrips 0) ≠ 0 := by rw [comes_first]; intro z; have := congrArg Complex.re z; norm_num at this
  have b : comesTo (twoStrips 1) ≠ 0 := by rw [comes_second]; norm_num
  have : even.share twoStrips 0 = 1 / 2 := by
    unfold Weights.share even; simp only [Fin.sum_univ_two, a, b, if_false]; norm_num
  rwa [this] at t

/-- the first strip, always -/
def firstOnly : Weights where
  of _ c := if c.val = 0 then 1 else 0
  pos {n} x hx := by
    obtain ⟨a, _⟩ := hx
    have : 0 < n := Fin.pos a
    exact lt_of_lt_of_le one_pos (by
      have := Finset.single_le_sum (f := fun i : Fin n => if i.val = 0 then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, this⟩)
      simpa using this)

theorem first_only_sum {n : ℕ} (h : 0 < n) : (∑ i : Fin n, if i.val = 0 then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨0, h⟩ : Fin n)]
  · simp
  · intro b _ hb; rw [if_neg fun e => hb (Fin.ext e)]
  · simp

/-- **If the first strip is always found, all but the second hold.** -/
theorem first_strip_has_three : FixedByTheSums firstOnly.world ∧ AmongTheOthers firstOnly.world ∧ FourOrMore.Pad firstOnly.world ∧ ¬ Vacant firstOnly.world := by
  refine ⟨fixed_of _ fun _ _ _ => rfl, fun _ F c _ _ x hx hy => (Weights.as_often _ _ _ _ _ _ _).2 rfl, fun n lt x hx c => ?_, fun v => ?_⟩
  · show AsOften _ _
    have n0 : 0 < n := Fin.pos c
    rw [Weights.as_often]; unfold Weights.share firstOnly
    simp only [first_only_sum n0, first_only_sum (show 0 < 4 by norm_num)]
    rfl
  · let x : Runs 2 := ![[], [(true, true)]]
    have hx : NotAll x := ⟨1, by
      simp only [x, comesTo, Matrix.cons_val_one, Matrix.cons_val_fin_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Simple.val]
      intro e; have := congrArg Complex.re e; simp at this⟩
    have t := firstOnly.ends x hx 0
    have u := tendsto_nhds_unique t (v x hx 0 rfl)
    unfold Weights.share firstOnly at u
    simp only [first_only_sum (show 0 < 2 by norm_num)] at u
    norm_num at u

/-- equal division below four strips, the squares from four on -/
noncomputable def smallEven : Weights where
  of {n} x c := if n < 4 then even.of x c else heft (x c)
  pos {n} x hx := by
    by_cases h : n < 4
    · simp only [h, if_true]; exact even.pos x hx
    · simp only [h, if_false]; exact turns_pos hx

/-- **Without the fourth, systems with fewer than four strips can follow a rule of their own.** -/
theorem small_has_three : FixedByTheSums smallEven.world ∧ Vacant smallEven.world ∧ AmongTheOthers smallEven.world ∧ ¬ FourOrMore.Pad smallEven.world := by
  have h2 : ∀ l r, comesTo l = comesTo r → heft l = heft r := fun l r e => by
    have := heft_is l; rw [e, heft_is r] at this
    exact_mod_cast (mul_left_cancel₀ (two_ne_zero' ℝ) this).symm
  have f : FixedByTheSums smallEven.world := fixed_of _ fun {n} x y h => by
    funext c; simp only [smallEven, even, h c, h2 _ _ (h c)]
  have v : Vacant smallEven.world := vacant_of _ fun {n} x i e => by
    simp only [smallEven, even, e]
    split_ifs with a b
    · rfl
    · exact absurd (by simp [comesTo]) b
    · decide
  have e : AmongTheOthers smallEven.world := fun {n} four F c lost hc x hx hy => by
    rw [Weights.as_often]
    have s : ∀ z : Runs n, smallEven.share z c = shares z c := fun z => by
      rw [shares_heft]; unfold Weights.share smallEven; simp only [Nat.not_lt.2 four, if_false]
    rw [s, s, squares_stay lost hc four hx hy]
  refine ⟨f, v, e, fun p => not_equal_split f v e p ?_⟩
  have t := smallEven.ends twoStrips twoStrips_left 0
  have a : comesTo (twoStrips 0) ≠ 0 := by rw [comes_first]; intro z; have := congrArg Complex.re z; norm_num at this
  have b : comesTo (twoStrips 1) ≠ 0 := by rw [comes_second]; norm_num
  have : smallEven.share twoStrips 0 = 1 / 2 := by
    unfold Weights.share smallEven even
    simp only [Fin.sum_univ_two, a, b, if_false, show (2 < 4) from by norm_num, if_true]; norm_num
  rwa [this] at t

end Others

end Minimal.Stages.Own.Two.Traces.Needed
