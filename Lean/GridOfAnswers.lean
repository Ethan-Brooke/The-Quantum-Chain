/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalSpace
import MinimalSquare

/-!
**The grid, built from what the least thing answers.**

Two rings are the least thing with a question in it, and a question of two rings points somewhere: it is an arrow in three numbers (`MinimalThree.lean`). In `MinimalSpace.lean` the thing hops along axes,
and the places are taken. Here they are not taken. For each hop one question is asked. On yes the thing goes one step the way that the question points, and on no one step the other way.
**A place is its answers added up,** and nothing else is said of places.

Then: its places make a grid exactly when it can go in every direction. So two sentences, on how the thing can go and on how many tallies there are, give the three axes and the grid together, and the grid lies in the same three numbers as the questions.
-/

set_option autoImplicit false

open Matrix Complex

namespace Minimal

open Simple (Bits turn Step step steps score self done Joined zs Ms)

/-! ## 1. A place is the answers added up -/

/-- some hops: for each, which axis was asked, and the answer. The latest stands first -/
abbrev Run (d : ℕ) : Type := List (Fin d × Bool)

variable {d : ℕ} (w : Fin d → Fin 3 → ℝ)

/-- **where a run gets to.** On yes one step the way that the question points, and on no one step the other way -/
def place : Run d → Fin 3 → ℝ
  | [] => 0
  | (a, s) :: r => (if s then w a else -w a) + place r

/-- how many more yes than no, axis by axis -/
def tally : Run d → Fin d → ℤ
  | [] => 0
  | (a, s) :: r => (if s then Pi.single a 1 else -Pi.single a 1) + tally r

theorem drift_add (p q : Fin d → ℝ) : drift w (p + q) = drift w p + drift w q := (driftMap w).map_add p q
theorem drift_sub (p q : Fin d → ℝ) : drift w (p - q) = drift w p - drift w q := (driftMap w).map_sub p q
theorem drift_neg (p : Fin d → ℝ) : drift w (-p) = -drift w p := (driftMap w).map_neg p
theorem drift_smul (c : ℝ) (p : Fin d → ℝ) : drift w (c • p) = c • drift w p := (driftMap w).map_smul c p
theorem drift_nought : drift w 0 = 0 := (driftMap w).map_zero

/-- a whole count, as numbers -/
def num (t : Fin d → ℤ) : Fin d → ℝ := fun a => (t a : ℝ)
theorem num_single (a : Fin d) : num (Pi.single a 1) = Pi.single a 1 := by funext b; by_cases h : b = a <;> simp [num, Pi.single_apply, h]
theorem num_add (t u : Fin d → ℤ) : num (t + u) = num t + num u := by funext a; simp [num]
theorem num_sub (t u : Fin d → ℤ) : num (t - u) = num t - num u := by funext a; simp [num]
theorem num_neg (t : Fin d → ℤ) : num (-t) = -num t := by funext a; simp [num]

/-- **1. The place goes by the tally,** and it is the sum of questions of `MinimalSpace`, with whole counts of hops where the wave stood -/
theorem place_is (r : Run d) : place w r = drift w (num (tally r)) := by
  induction r with
  | nil => rw [place, tally, show num (0 : Fin d → ℤ) = 0 by funext a; simp [num], drift_nought]
  | cons h r ih =>
    obtain ⟨a, s⟩ := h
    rw [place, tally, num_add, drift_add, ← ih]
    cases s
    · simp only [Bool.false_eq_true, if_false]; rw [num_neg, num_single, drift_neg, drift_one]
    · simp only [if_true]; rw [num_single, drift_one]

/-- **2. A place doesn't say in what order.** The same hops in another order get to the same place -/
theorem the_order_is_not_told {r r' : Run d} (h : r.Perm r') : place w r = place w r' := by
  induction h with
  | nil => rfl
  | cons x _ ih => obtain ⟨a, s⟩ := x; rw [place, place, ih]
  | swap x y l => obtain ⟨a, s⟩ := x; obtain ⟨b, t⟩ := y; simp only [place]; abel
  | trans _ _ i j => exact i.trans j

/-- **3. There and back is home** -/
theorem there_and_back (a : Fin d) (s : Bool) (r : Run d) : place w ((a, !s) :: (a, s) :: r) = place w r := by cases s <;> simp [place]

/-- **4. Every tally is had by some run** -/
theorem every_tally_is_had (t : Fin d → ℤ) : ∃ r : Run d, tally r = t := by
  classical
  have one : ∀ (a : Fin d) (k : ℤ) (r : Run d), ∃ r', tally r' = Pi.single a k + tally r := by
    intro a k r
    induction k using Int.induction_on with
    | zero => exact ⟨r, by simp⟩
    | succ k ih => obtain ⟨r', h⟩ := ih; exact ⟨(a, true) :: r', by rw [tally, h, add_comm (k : ℤ) 1, Pi.single_add]; simp [add_assoc]⟩
    | pred k ih => obtain ⟨r', h⟩ := ih; exact ⟨(a, false) :: r', by rw [tally, h, sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), Pi.single_add, Pi.single_neg, add_assoc]; simp [Pi.single_neg]⟩
  have all : ∀ F : Finset (Fin d), ∃ r : Run d, tally r = ∑ a ∈ F, Pi.single a (t a) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨[], rfl⟩
    | insert a F h ih => obtain ⟨r, e⟩ := ih; obtain ⟨r', e'⟩ := one a (t a) r; exact ⟨r', by rw [e', e, Finset.sum_insert h]⟩
  obtain ⟨r, e⟩ := all Finset.univ
  exact ⟨r, by rw [e]; exact Finset.univ_sum_single t⟩

/-! ## 2. When the places make a grid -/

/-- **up to any distance there are finitely many tallies.** So no place has tallies without end, and places don't crowd -/
def Finitely : Prop := ∀ R : ℝ, {t : Fin d → ℤ | drift w (num t) ⬝ᵥ drift w (num t) ≤ R}.Finite

theorem dot_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
theorem one_le_dot {k : ℕ} (v : Fin k → ℝ) (i : Fin k) : v i * v i ≤ v ⬝ᵥ v := Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- where it can go in every direction, going far takes it far -/
theorem far_is_far (g : Goes w) : ∃ c : ℝ, 0 < c ∧ ∀ p : Fin d → ℝ, c * (p ⬝ᵥ p) ≤ drift w p ⬝ᵥ drift w p := by
  have ker : LinearMap.ker (driftMap w) = ⊥ := LinearMap.ker_eq_bot'.2 fun p hp => by_contra fun n => g p n hp
  obtain ⟨K, K0, hK⟩ := (driftMap w).exists_antilipschitzWith ker
  have b : ∀ p : Fin d → ℝ, p ⬝ᵥ p ≤ d * (K : ℝ) ^ 2 * (drift w p ⬝ᵥ drift w p) := fun p => by
    have n1 : ‖p‖ ≤ K * ‖drift w p‖ := by
      have := hK.le_mul_dist p 0; rw [dist_zero_right, map_zero, dist_zero_right] at this; exact this
    have n2 : ‖drift w p‖ ^ 2 ≤ drift w p ⬝ᵥ drift w p := by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖drift w p i‖
      have : ‖drift w p‖ ≤ ‖drift w p i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
      calc ‖drift w p‖ ^ 2 ≤ ‖drift w p i‖ ^ 2 := by gcongr
        _ = drift w p i * drift w p i := by rw [Real.norm_eq_abs, sq_abs, sq]
        _ ≤ _ := one_le_dot _ i
    calc p ⬝ᵥ p = ∑ a, p a * p a := rfl
      _ ≤ ∑ _a : Fin d, ‖p‖ ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← sq, ← sq_abs, ← Real.norm_eq_abs]; have := norm_le_pi_norm p a; gcongr
      _ = d * ‖p‖ ^ 2 := by simp
      _ ≤ d * (K * ‖drift w p‖) ^ 2 := by gcongr
      _ = d * (K : ℝ) ^ 2 * ‖drift w p‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨1 / (d * (K : ℝ) ^ 2 + 1), by positivity, fun p => ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [b p, dot_nonneg (drift w p)]

/-- **5. It can go in every direction exactly when its places make a grid.** The left side is of long waves (`MinimalSpace`). The right side is of whole hops, and says that there are finitely many tallies up to any distance -/
theorem goes_iff_finitely : Goes w ↔ Finitely w := by
  constructor
  · intro g R
    obtain ⟨c, c0, h⟩ := far_is_far w g
    obtain ⟨N, hN⟩ := exists_nat_gt (R / c)
    refine (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N).finite_toSet.subset fun t ht => ?_
    have q : num t ⬝ᵥ num t < N := by
      refine lt_of_le_of_lt ?_ hN; rw [le_div_iff₀ c0, mul_comm]; exact (h _).trans ht
    have a1 : ∀ a, |t a| ≤ N := fun a => by
      have s : ((t a * t a : ℤ) : ℝ) < N := by push_cast; exact (one_le_dot (num t) a).trans_lt q
      have s' : t a * t a < N := by exact_mod_cast s
      by_contra n; push Not at n
      have := abs_mul_abs_self (t a); nlinarith [abs_nonneg (t a)]
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun a => Finset.mem_Icc.2 (abs_le.1 (a1 a)))
  · intro f p p0 e
    -- follow the direction in which it does not go, by whole hops
    let t : ℕ → Fin d → ℤ := fun k a => ⌊(k : ℝ) * p a⌋
    let W : ℝ := ∑ i, (∑ a, |w a i|) ^ 2
    have near : ∀ k, drift w (num (t k)) ⬝ᵥ drift w (num (t k)) ≤ W := fun k => by
      have e1 : drift w (num (t k)) = drift w (fun a => -Int.fract ((k : ℝ) * p a)) := by
        have : num (t k) = (k : ℝ) • p + fun a => -Int.fract ((k : ℝ) * p a) := by
          funext a; simp only [num, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [Int.floor_add_fract ((k : ℝ) * p a)]
        rw [this, drift_add, drift_smul, e, smul_zero, zero_add]
      rw [e1]
      refine Finset.sum_le_sum fun i _ => ?_
      have : |drift w (fun a => -Int.fract ((k : ℝ) * p a)) i| ≤ ∑ a, |w a i| := by
        rw [drift, Finset.sum_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg (Int.fract_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
      rw [← sq, ← sq_abs]; have := abs_nonneg (drift w (fun a => -Int.fract ((k : ℝ) * p a)) i); gcongr
    obtain ⟨a, ha⟩ := Function.ne_iff.1 p0
    have fin := (f W).image fun u : Fin d → ℤ => |u a|
    obtain ⟨B, hB⟩ := fin.bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt (((B : ℝ) + 1) / |p a|)
    have p1 : 0 < |p a| := abs_pos.2 ha
    have s := hB ⟨t k, near k, rfl⟩
    have big : (B : ℝ) + 1 < |(k : ℝ) * p a| := by rw [abs_mul, Nat.abs_cast]; exact (div_lt_iff₀ p1).1 hk
    have s' : |((t k a : ℤ) : ℝ)| ≤ B := by exact_mod_cast s
    have fl : |(k : ℝ) * p a - (t k a : ℤ)| ≤ 1 := by
      rw [show (k : ℝ) * p a - (t k a : ℤ) = Int.fract ((k : ℝ) * p a) from rfl, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    have tri := abs_sub_abs_le_abs_sub ((k : ℝ) * p a) ((t k a : ℤ) : ℝ)
    linarith

/-- **6. A grid.** Then each tally has a place of its own, and no two places are nearer than some distance -/
theorem a_grid (g : Goes w) : (∀ r r' : Run d, place w r = place w r' ↔ tally r = tally r') ∧
    ∃ c : ℝ, 0 < c ∧ ∀ r r' : Run d, tally r ≠ tally r' → c ≤ (place w r - place w r') ⬝ᵥ (place w r - place w r') := by
  obtain ⟨c, c0, h⟩ := far_is_far w g
  have apart : ∀ r r' : Run d, tally r ≠ tally r' → c ≤ (place w r - place w r') ⬝ᵥ (place w r - place w r') := fun r r' n => by
    rw [place_is, place_is, ← drift_sub, ← num_sub]
    refine le_trans ?_ (h _)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (sub_ne_zero.2 n)
    have one : (1 : ℝ) ≤ num (tally r - tally r') ⬝ᵥ num (tally r - tally r') := by
      refine le_trans ?_ (one_le_dot _ a)
      have : 1 ≤ (tally r - tally r') a * (tally r - tally r') a := by have := mul_self_pos.2 ha; omega
      show (1 : ℝ) ≤ ((tally r - tally r') a : ℤ) * ((tally r - tally r') a : ℤ); exact_mod_cast this
    nlinarith
  refine ⟨fun r r' => ⟨fun e => by_contra fun n => ?_, fun e => by rw [place_is, place_is, e]⟩, c, c0, apart⟩
  have := apart r r' n; rw [e, sub_self, zero_dotProduct] at this; linarith

/-- **7. The grid of three directions.** A place is the answers added up. Say two things: up to any distance there are finitely many tallies, and there is nothing to ask of the thing but which way it goes. Then there are three axes,
no more and no fewer; the places are the whole tallies of three counts, one place to each, every one reached, and no two nearer than some distance -/
theorem the_grid (f : Finitely w) (n : NoRest w) : d = 3 ∧ (∀ r r' : Run d, place w r = place w r' ↔ tally r = tally r') ∧ (∀ t : Fin d → ℤ, ∃ r : Run d, tally r = t) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ r r' : Run d, tally r ≠ tally r' → c ≤ (place w r - place w r') ⬝ᵥ (place w r - place w r') :=
  have g := (goes_iff_finitely w).2 f
  ⟨three_from_two_sentences w g n, (a_grid w g).1, every_tally_is_had, (a_grid w g).2⟩

/-- **8. And the other way:** three axes that are a grid leave nothing else to ask. So the two sentences are what a grid of three directions is -/
theorem the_grid_iff : (Finitely w ∧ NoRest w) ↔ (d = 3 ∧ Finitely w) := by
  refine ⟨fun h => ⟨(the_grid w h.1 h.2).1, h.1⟩, ?_⟩
  rintro ⟨rfl, f⟩
  refine ⟨f, (no_rest_iff w).2 fun r => ?_⟩
  have g := (goes_iff_finitely w).2 f
  exact LinearMap.surjective_of_injective ((injective_iff_map_eq_zero (driftMap w)).2 fun p hp => by_contra fun q => g p q hp) r

/-- **9. The plain cubic grid.** Where it goes at one speed, the questions of any two axes are square, and how far it is between two places, squared, is the squares of the three differences added up -/
theorem the_plain_grid (unit : ∀ a, w a ⬝ᵥ w a = 1) (o : OneSpeed w) (r r' : Run d) : (place w r - place w r') ⬝ᵥ (place w r - place w r') = ∑ a, (((tally r a - tally r' a) ^ 2 : ℤ) : ℝ) := by
  rw [place_is, place_is, ← drift_sub, ← num_sub, drift_dot]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [(one_speed_iff w unit).1 o a b hb.symm, mul_zero]) (by simp), unit, mul_one]
  simp only [num, Pi.sub_apply]; push_cast; ring

/-! ## 3. Fewer, and more -/

/-- **10. With fewer axes the places lie in a plane, or a line,** and one question is square to all of them -/
theorem fewer_lie_flat (h : d < 3) : ∃ u : Fin 3 → ℝ, u ≠ 0 ∧ ∀ r : Run d, u ⬝ᵥ place w r = 0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin d → ℝ) := { toFun := fun r a => w a ⬝ᵥ r, map_add' := fun r s => by funext a; exact dotProduct_add _ _ _, map_smul' := fun c r => by funext a; simp }
  obtain ⟨u, u0, hu⟩ : ∃ u, u ≠ 0 ∧ f u = 0 := by
    by_contra c; push Not at c
    have inj : Function.Injective f := (injective_iff_map_eq_zero _).2 fun r hr => by_contra fun n => c r n hr
    have := LinearMap.finrank_le_finrank_of_injective inj
    simp at this; omega
  refine ⟨u, u0, fun r => ?_⟩
  rw [place_is, drift, dotProduct_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [dotProduct_smul, dotProduct_comm, show w a ⬝ᵥ u = 0 from congrFun hu a, smul_zero]

/-- **11. With more than three, counts pile up.** Up to some distance there are tallies without end, whichever way the questions point -/
theorem more_pile_up (h : 3 < d) : ¬ Finitely w := fun f => by
  obtain ⟨p, p0, e⟩ := four_are_too_many w h
  exact (goes_iff_finitely w).2 f p p0 e

/-- **they may come home without going back.** Four questions that point to the corners of a tetrahedron: one step along each, and it is where it began -/
theorem round_by_four : let w : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]; place w [(0, true), (1, true), (2, true), (3, true)] = 0 := by
  intro w; funext i; fin_cases i <;> simp [place, w]

/-! ## 4. A whole step at a time -/

/-- some whole steps, each a hop along every axis -/
def wholeSteps (L : List (Fin d → Bool)) : Run d := L.flatMap fun s => List.ofFn fun a => (a, s a)

theorem tally_append (r r' : Run d) : tally (r ++ r') = tally r + tally r' := by
  induction r with
  | nil => simp [tally]
  | cons h r ih => obtain ⟨a, s⟩ := h; rw [List.cons_append, tally, tally, ih, add_assoc]

theorem tally_step (s : Fin d → Bool) (b : Fin d) : tally (List.ofFn fun a => (a, s a)) b = if s b then 1 else -1 := by
  have sum : ∀ r : Run d, tally r = (r.map fun h => if h.2 then Pi.single h.1 (1 : ℤ) else -Pi.single h.1 1).sum := fun r => by
    induction r with
    | nil => rfl
    | cons h r ih => obtain ⟨a, s⟩ := h; rw [tally, List.map_cons, List.sum_cons, ih]
  rw [sum, List.map_ofFn, List.sum_ofFn, Finset.sum_apply, Finset.sum_eq_single b (fun a _ h => by simp only [Function.comp]; split_ifs <;> simp [h.symm]) (by simp)]
  simp only [Function.comp]; split_ifs <;> simp

theorem tally_steps (L : List (Fin d → Bool)) (b : Fin d) : tally (wholeSteps L) b = (L.map fun s => if s b then (1 : ℤ) else -1).sum := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [wholeSteps, List.flatMap_cons, tally_append, Pi.add_apply, tally_step, List.map_cons, List.sum_cons, ← ih]; rfl

/-- **12. After `k` whole steps** it can be at just those places that are at most `k` off along each axis, and off by an even number less than `k` -/
theorem after_whole_steps (k : ℕ) (t : Fin d → ℤ) : (∃ L : List (Fin d → Bool), L.length = k ∧ tally (wholeSteps L) = t) ↔ ∀ a, |t a| ≤ k ∧ Even ((k : ℤ) - t a) := by
  constructor
  · rintro ⟨L, rfl, rfl⟩ a
    rw [tally_steps]
    induction L with
    | nil => simp
    | cons s L ih =>
      obtain ⟨i1, i2⟩ := ih
      rw [List.map_cons, List.sum_cons, List.length_cons]
      rw [abs_le] at i1 ⊢
      obtain ⟨c, hc⟩ := i2
      cases s a
      · simp only [Bool.false_eq_true, if_false]; push_cast; exact ⟨by constructor <;> omega, ⟨c + 1, by omega⟩⟩
      · simp only [if_true]; push_cast; exact ⟨by constructor <;> omega, ⟨c, by omega⟩⟩
  · intro h
    -- along axis `a`, yes for the first `(k + t a) / 2` steps, and no for the rest
    have y : ∀ a, ∃ y : ℕ, y ≤ k ∧ t a = 2 * y - k := fun a => by
      obtain ⟨h1, c, hc⟩ := h a; rw [abs_le] at h1; exact ⟨((k : ℤ) - c).toNat, by omega, by omega⟩
    choose y hy ht using y
    refine ⟨(List.range k).map fun i a => decide (i < y a), by simp, funext fun a => ?_⟩
    rw [tally_steps, List.map_map, ht a]
    have : ∀ (n m : ℕ), ((List.range n).map fun i => if decide (i < m) then (1 : ℤ) else -1).sum = 2 * (min m n : ℕ) - n := fun n m => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        by_cases c : n < m <;> simp [c] <;> omega
    have := this k (y a); rw [min_eq_left (hy a)] at this; exact this

/-- **13. Two grids, each at the middles of the other's cubes.** Whole steps reach a place exactly when its three counts are all even or all odd -/
theorem two_grids (t : Fin d → ℤ) : (∃ L : List (Fin d → Bool), tally (wholeSteps L) = t) ↔ ∀ a b, Even (t a - t b) := by
  constructor
  · rintro ⟨L, h⟩ a b
    have := (after_whole_steps L.length t).1 ⟨L, rfl, h⟩
    obtain ⟨c, hc⟩ := (this a).2; obtain ⟨c', hc'⟩ := (this b).2; exact ⟨c' - c, by omega⟩
  · intro h
    rcases isEmpty_or_nonempty (Fin d) with e | ⟨⟨o⟩⟩
    · exact ⟨[], funext fun a => e.elim a⟩
    · -- enough steps, and of the right kind
      let K : ℕ := 2 * (∑ a, (t a).natAbs) + (t o).natAbs
      obtain ⟨L, -, hL⟩ := (after_whole_steps K t).2 fun a => by
        have le : (t a).natAbs ≤ ∑ a, (t a).natAbs := Finset.single_le_sum (f := fun a => (t a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        obtain ⟨c, hc⟩ := h a o
        refine ⟨by rw [Int.abs_eq_natAbs]; simp only [K]; omega, ?_⟩
        rw [Int.even_iff]; simp only [K]; push_cast; rcases abs_cases (t o) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] <;> omega
      exact ⟨L, hL⟩

/-! ## 5. What a page can tell of a run -/

/-- two readings that agree at one ring and are opposite everywhere else, side by side -/
def onOne {n : ℕ} (k : Fin n) (s : Bool) : List (Bits n) := [fun p => if p = k then (s, s) else (false, false), fun p => if p = k then (s, s) else (true, true)]

/-- **the marks that a run leaves, side by side.** Each hop leaves one on the ring of its axis, for yes as it is and for no turned over. And there is one on a ring that no hop touches -/
def marks : Run d → List (Bits (d + 1))
  | [] => onOne 0 true
  | (a, s) :: r => onOne a.succ s ++ marks r

theorem onOne_num {n : ℕ} (k : Fin n) (s : Bool) : zs (onOne k s) = Pi.single k (if s then 2 * (1 + I) else -(2 * (1 + I))) := by
  funext p
  by_cases h : p = k
  · subst h; cases s <;> simp [zs, onOne, Simple.z] <;> ring
  · simp [zs, onOne, Simple.z, h]; ring

theorem marks_num (r : Run d) : zs (marks r) 0 = 2 * (1 + I) ∧ ∀ a : Fin d, zs (marks r) a.succ = 2 * (1 + I) * (tally r a : ℤ) := by
  induction r with
  | nil => rw [marks, onOne_num]; exact ⟨by simp, fun a => by rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]; simp [tally]⟩
  | cons h r ih =>
    obtain ⟨b, s⟩ := h
    rw [marks, Simple.zs_append, onOne_num]
    refine ⟨by rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm, ih.1, zero_add], fun a => ?_⟩
    rw [Pi.add_apply, ih.2 a, tally, Pi.add_apply]
    by_cases e : a = b
    · subst e; cases s <;> simp <;> ring
    · rw [Pi.single_eq_of_ne fun q => e (Fin.succ_injective _ q)]; cases s <;> simp [e]

/-- **14. All that a page can tell of the marks is the tally.** Merge any runs of lines, and count what is left. Two runs of hops are told apart by some such count exactly when their tallies are not the same. No order is told, and no hop that was taken back -/
theorem what_a_page_can_tell {m : ℕ} {σ : Fin m → Equiv.Perm (Fin (d + 1))} (h : Joined σ) (r r' : Run d) :
    (∀ S : List (List (Step (d + 1) m)), self (done σ S (marks r)) = self (done σ S (marks r'))) ↔ tally r = tally r' := by
  constructor
  · intro H; funext a
    have val : ∀ (b : ℤ) (q : Run d), ∃ S : List (List (Step (d + 1) m)), ∀ q : Run d, (self (done σ S (marks q)) : ℝ) = 16 * ((b : ℝ) + tally q a) ^ 2 := fun b _ => by
      let G : Matrix (Fin (d + 1)) (Fin (d + 1)) GaussianInt := of fun i j => if i = 0 then if j = 0 then (b : GaussianInt) else if j = a.succ then 1 else 0 else 0
      obtain ⟨S, hS⟩ := Simple.twice h G
      refine ⟨S, fun q => ?_⟩
      obtain ⟨m0, m1⟩ := marks_num q
      have row : ∀ i, (Ms σ S *ᵥ zs (marks q)) i = if i = 0 then 4 * (1 + I) * ((b : ℤ) + tally q a : ℂ) else 0 := fun i => by
        rw [hS, Matrix.smul_mulVec, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_succ]
        by_cases i0 : i = 0
        · subst i0
          rw [Finset.sum_eq_single a (fun c _ hc => by simp [G, hc]) (by simp), m0, m1]
          simp [G]; ring
        · simp [G, i0]
      rw [self_sum, Simple.done_is, Finset.sum_eq_single 0 (fun i _ hi => by rw [row, if_neg hi, map_zero]) (by simp), row, if_pos rfl]
      have e : (4 * (1 + I) * ((b : ℤ) + tally q a : ℂ)) = (4 * (1 + I)) * (((b : ℝ) + tally q a : ℝ) : ℂ) := by push_cast; ring
      rw [e, map_mul, normSq_ofReal, map_mul, normSq_apply (1 + I), normSq_apply 4]; simp; ring
    obtain ⟨S0, h0⟩ := val 0 r; obtain ⟨S1, h1⟩ := val 1 r
    have e0 := h0 r; have e0' := h0 r'; have e1 := h1 r; have e1' := h1 r'
    rw [H S0, e0'] at e0; rw [H S1, e1'] at e1; push_cast at e0 e1
    have : (tally r a : ℝ) = tally r' a := by nlinarith
    exact_mod_cast this
  · intro e S
    have z : zs (marks r) = zs (marks r') := by
      funext p; refine Fin.cases ?_ (fun a => ?_) p
      · rw [(marks_num r).1, (marks_num r').1]
      · rw [(marks_num r).2, (marks_num r').2, e]
    have : (self (done σ S (marks r)) : ℝ) = self (done σ S (marks r')) := by rw [self_sum, self_sum, Simple.done_is, Simple.done_is, z]
    exact_mod_cast this

end Minimal
#print axioms Minimal.place_is
#print axioms Minimal.the_order_is_not_told
#print axioms Minimal.goes_iff_finitely
#print axioms Minimal.a_grid
#print axioms Minimal.the_grid
#print axioms Minimal.the_grid_iff
#print axioms Minimal.the_plain_grid
#print axioms Minimal.fewer_lie_flat
#print axioms Minimal.more_pile_up
#print axioms Minimal.after_whole_steps
#print axioms Minimal.two_grids
#print axioms Minimal.what_a_page_can_tell
