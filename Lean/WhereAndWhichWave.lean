/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import Paper50Statement

/-!
**Where a system is, and which phase a hop gives it.**

Four strips stand for four positions in a circle. A hop takes each position to the next, and it is a process. Four waves keep their form under it and are only multiplied by a power of `I`. To ask which wave it is, is a question of the kind that experiments ask. The more is settled of the one, the less is settled of the other, and the bound is met by whole numbers.

The second part is about two strips: how far it is settled at which strip the system is, and how far its next hop has a preferred direction.
-/

set_option autoImplicit false
open Matrix Complex
namespace Paper50.Bridge.Waves

/-! ## 1. Four positions and four waves -/

/-- every strip is taken to the next one, and the last to the first -/
def hop : Process 4 := [.swap 2 3, .swap 1 2, .swap 0 1]

theorem hop_moves (x : Config 4) (a : Fin 4) : run hop x (a + 1) = x a := by
  fin_cases a <;> simp [run, hop, Move.act, Equiv.swap_apply_def]

/-- the four waves: from one strip to the next the phase goes on by `k` steps -/
noncomputable def wave (k a : Fin 4) : ℂ := I ^ (k.val * a.val)

/-- what is found one strip further on is behind by `k` steps: a hop multiplies the wave by a power of `I` -/
theorem hop_wave (k a : Fin 4) : wave k (a + 1) = I ^ k.val * wave k a := by
  have h3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h6 : (I : ℂ) ^ 6 = -1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, I_sq]; norm_num
  have h9 : (I : ℂ) ^ 9 = I := by rw [show 9 = 4 * 2 + 1 from rfl, pow_add, pow_mul, I_pow_four]; simp
  fin_cases k <;> fin_cases a <;> simp [wave, h3, h6, h9]

/-- which wave it is: the operator of the question -/
noncomputable def ask : Matrix (Fin 4) (Fin 4) ℂ := of fun k a => star (wave k a)

/-- the four parts of it. Part `s` takes strip `k + s` to strip `k` and then steps strip `k` as often as is needed -/
def part (s : Fin 4) : Process 4 :=
  (List.replicate (3 * s.val) hop).flatten ++ (List.finRange 4).flatMap fun k => List.replicate (3 * k.val * (k + s).val) (.step k)

theorem split (u v : Process 4) : matrix (u ++ v) = matrix v * matrix u := by simp [matrix]

theorem hop_matrix : matrix hop = of fun a b : Fin 4 => if a = b + 1 then 1 else 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [matrix, hop, Move.matrix, mul_apply, Fin.sum_univ_four, Equiv.swap_apply_def]

theorem hops_matrix (s : ℕ) : matrix (List.replicate s hop).flatten = of fun a b : Fin 4 => if a = b + (Fin.ofNat 4 s) then 1 else 0 := by
  induction s with
  | zero => ext a b; simp [matrix, one_apply, Fin.ofNat]
  | succ s ih =>
    rw [List.replicate_succ, List.flatten_cons, split, ih, hop_matrix]
    ext a b
    simp only [mul_apply, of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (b + 1)]
    · simp only [if_true]; congr 1
      have : b + 1 + Fin.ofNat 4 s = b + Fin.ofNat 4 (s + 1) := by
        apply Fin.ext; simp [Fin.val_add, Fin.ofNat]; omega
      rw [this]
    · intro c _ h; rw [if_neg h]
    · simp

theorem steps_matrix (n : ℕ) (k : Fin 4) : matrix (List.replicate n (.step k)) = diagonal fun b : Fin 4 => if b = k then I ^ n else 1 := by
  induction n with
  | zero => simp [matrix]
  | succ n ih =>
    rw [show List.replicate (n + 1) (Move.step k) = [.step k] ++ List.replicate n (.step k) from rfl, split, ih]
    simp only [matrix, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, Move.matrix, diagonal_mul_diagonal]
    congr 1; funext b; split_ifs <;> simp [pow_succ]

theorem turned (f : Fin 4 → ℕ) : matrix ((List.finRange 4).flatMap fun k => List.replicate (f k) (.step k)) = diagonal fun b : Fin 4 => I ^ f b := by
  have : (List.finRange 4) = [0, 1, 2, 3] := by decide
  rw [this]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, split, steps_matrix, diagonal_mul_diagonal]
  congr 1; funext b; fin_cases b <;> simp

/-- **Which wave it is can be asked in the model.** The operator is that of a coherent sum of four processes, and done and then undone it multiplies by 4 -/
theorem can_be_asked : (∃ S : CoherentSum 4, S.matrix = ask) ∧ askᴴ * ask = (2 : ℂ) ^ 2 • 1 := by
  have i3 : ∀ n : ℕ, (I : ℂ) ^ (3 * n) = star (I ^ n) := fun n => by
    rw [pow_mul, show (I : ℂ) ^ 3 = star I by rw [pow_succ, I_sq]; simp, star_pow]
  have key : ∀ s, matrix (part s) = of fun k a : Fin 4 => if a = k + s then star (wave k a) else 0 := fun s => by
    rw [part, split, turned, hops_matrix]
    ext k a
    rw [diagonal_mul]
    simp only [of_apply, mul_ite, mul_one, mul_zero]
    have e : k = a + Fin.ofNat 4 (3 * s.val) ↔ a = k + s := by revert k a s; decide
    by_cases h : a = k + s
    · rw [if_pos (e.2 h), if_pos h, h, wave, mul_assoc, i3]
    · rw [if_neg fun x => h (e.1 x), if_neg h]
  refine ⟨⟨[part 0, part 1, part 2, part 3], ?_⟩, ?_⟩
  · simp only [CoherentSum.matrix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, key]
    ext k a
    simp only [Matrix.add_apply, of_apply, ask]
    fin_cases k <;> fin_cases a <;> simp
  · have w : ∀ a b, (askᴴ * ask) a b = ∑ k, wave k a * star (wave k b) := fun a b => by simp [ask, mul_apply, conjTranspose_apply]
    have h3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have h6 : (I : ℂ) ^ 6 = -1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, I_sq]; norm_num
    have h9 : (I : ℂ) ^ 9 = I := by rw [show 9 = 4 * 2 + 1 from rfl, pow_add, pow_mul, I_pow_four]; simp
    have m3 : (-I : ℂ) ^ 3 = I := by rw [neg_pow, h3]; ring
    have m6 : (-I : ℂ) ^ 6 = -1 := by rw [neg_pow, h6]; ring
    have m9 : (-I : ℂ) ^ 9 = -I := by rw [neg_pow, h9]; ring
    ext a b
    rw [w]
    fin_cases a <;> fin_cases b <;> simp [wave, Fin.sum_univ_four, h3, h6, h9, m3, m6, m9, one_apply] <;> apply Complex.ext <;> norm_num

/-- all the squares together -/
noncomputable def total {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ a, normSq (v a)

theorem total_is {n : ℕ} (v : Fin n → ℂ) : ((total v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  unfold total; push_cast; rw [dotProduct]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]

theorem total_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ total v := Finset.sum_nonneg fun _ _ => normSq_nonneg _

/-- the question loses nothing: the squares over the waves are four times those over the strips -/
theorem total_ask (v : Fin 4 → ℂ) : total (ask *ᵥ v) = 4 * total v := by
  have : ((total (ask *ᵥ v) : ℝ) : ℂ) = ((4 * total v : ℝ) : ℂ) := by
    rw [total_is, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, can_be_asked.2, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← total_is]; push_cast; ring
  exact_mod_cast this

theorem wave_one (k a : Fin 4) : ‖wave k a‖ = 1 := by simp [wave]
theorem asked (v : Fin 4 → ℂ) (k : Fin 4) : (ask *ᵥ v) k = ∑ a, star (wave k a) * v a := by simp [ask, mulVec, dotProduct]

/-- the amplitude at a strip, from those of the waves -/
theorem back (v : Fin 4 → ℂ) (a : Fin 4) : 4 * v a = ∑ k, wave k a * (ask *ᵥ v) k := by
  have h : askᴴ *ᵥ (ask *ᵥ v) = (4 : ℂ) • v := by rw [mulVec_mulVec, can_be_asked.2, smul_mulVec, one_mulVec]; norm_num
  have := congrFun h a
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this]; simp [ask, mulVec, dotProduct, conjTranspose_apply]

/-- **What is settled of the one is open of the other.** (a) If the system is at one strip, all four waves have the same share, one quarter. (b) If it is one wave, all four strips have the same share, one quarter -/
theorem one_or_the_other (v : Fin 4 → ℂ) :
    (∀ a, (∀ b, b ≠ a → v b = 0) → ∀ k, normSq ((ask *ᵥ v) k) = total (ask *ᵥ v) / 4) ∧
    ∀ k, (∀ j, j ≠ k → (ask *ᵥ v) j = 0) → ∀ a, normSq (v a) = total v / 4 := by
  constructor
  · intro a h k
    have t : total v = normSq (v a) := Finset.sum_eq_single a (fun b _ hb => by rw [h b hb, map_zero]) (by simp)
    rw [total_ask, t, asked, Finset.sum_eq_single a (fun b _ hb => by rw [h b hb, mul_zero]) (by simp), normSq_mul, normSq_eq_norm_sq, norm_star, wave_one]; ring
  · intro k h a
    have t : 4 * total v = normSq ((ask *ᵥ v) k) := by rw [← total_ask]; exact Finset.sum_eq_single k (fun b _ hb => by rw [h b hb, map_zero]) (by simp)
    have b := back v a
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [h j hj, mul_zero]) (by simp)] at b
    have := congrArg normSq b
    rw [normSq_mul, normSq_mul, normSq_eq_norm_sq (wave k a), wave_one, ← t] at this
    norm_num at this; linarith

/-- the square of a sum of sizes over the places where something is, by the number of these places -/
theorem by_number {n : ℕ} (v : Fin n → ℂ) : (∑ a, ‖v a‖) ^ 2 ≤ (Finset.univ.filter fun a => v a ≠ 0).card * total v := by
  classical
  have e : ∑ a, ‖v a‖ = ∑ a ∈ Finset.univ.filter fun a => v a ≠ 0, 1 * ‖v a‖ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by split_ifs with h <;> simp_all
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold total
  simp only [normSq_eq_norm_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity

/-- **The number of strips at which it can be found, times the number of waves that it can be found to be, is at least four** -/
theorem numbers (v : Fin 4 → ℂ) (h : v ≠ 0) :
    4 ≤ (Finset.univ.filter fun a => v a ≠ 0).card * (Finset.univ.filter fun k => (ask *ᵥ v) k ≠ 0).card := by
  classical
  set m := (Finset.univ.filter fun a => v a ≠ 0).card
  set w := (Finset.univ.filter fun k => (ask *ᵥ v) k ≠ 0).card
  have pos : 0 < total v := by
    refine lt_of_le_of_ne (total_nonneg v) fun e => h (funext fun a => ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => normSq_nonneg (v a)).1 e.symm a (Finset.mem_univ a)
    exact normSq_eq_zero.1 this
  have each : ∀ a, 4 * normSq (v a) ≤ w * total v := fun a => by
    have n1 : 4 * ‖v a‖ ≤ ∑ k, ‖(ask *ᵥ v) k‖ := by
      have := congrArg (fun x : ℂ => ‖x‖) (back v a)
      rw [norm_mul] at this; norm_num at this; rw [this]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul, wave_one, one_mul])
    have n2 := by_number (ask *ᵥ v)
    rw [total_ask] at n2
    have n3 : (4 * ‖v a‖) ^ 2 ≤ (∑ k, ‖(ask *ᵥ v) k‖) ^ 2 := pow_le_pow_left₀ (by positivity) n1 2
    rw [normSq_eq_norm_sq]; nlinarith
  have all : 4 * total v ≤ m * (w * total v) := by
    have : total v = ∑ a ∈ Finset.univ.filter fun a => v a ≠ 0, normSq (v a) := by
      unfold total; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by split_ifs with x <;> simp_all
    calc 4 * total v = ∑ a ∈ Finset.univ.filter fun a => v a ≠ 0, 4 * normSq (v a) := by rw [this, Finset.mul_sum]
      _ ≤ ∑ a ∈ Finset.univ.filter fun a => v a ≠ 0, (w * total v : ℝ) := Finset.sum_le_sum fun a _ => each a
      _ = m * (w * total v) := by simp [m]
  have : (4 : ℝ) ≤ m * w := by
    by_contra x; push Not at x
    nlinarith
  exact_mod_cast this

/-- **The share of any one strip and the share of any one wave are together at most three halves,** and with the amplitudes 3, 1, 1, 1 they are three quarters each -/
theorem shares (v : Fin 4 → ℂ) (h : v ≠ 0) (a k : Fin 4) :
    normSq (v a) / total v + normSq ((ask *ᵥ v) k) / total (ask *ᵥ v) ≤ 3 / 2 := by
  classical
  have pos : 0 < total v := by
    refine lt_of_le_of_ne (total_nonneg v) fun e => h (funext fun a => ?_)
    exact normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => normSq_nonneg (v a)).1 e.symm a (Finset.mem_univ a))
  set r := ∑ b ∈ Finset.univ.erase a, ‖v b‖ with hr
  have r0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have n1 : ‖(ask *ᵥ v) k‖ ≤ ‖v a‖ + r := by
    rw [asked, hr, Finset.add_sum_erase _ (fun b => ‖v b‖) (Finset.mem_univ a)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by rw [norm_mul, norm_star, wave_one, one_mul])
  have n2 : r ^ 2 ≤ 3 * (total v - ‖v a‖ ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase a) (fun _ => (1 : ℝ)) (fun b => ‖v b‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at this
    have t : ∑ b ∈ Finset.univ.erase a, ‖v b‖ ^ 2 = total v - ‖v a‖ ^ 2 := by
      unfold total; simp only [normSq_eq_norm_sq]; rw [← Finset.add_sum_erase _ (fun b => ‖v b‖ ^ 2) (Finset.mem_univ a)]; ring
    rw [t, show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num] at this; exact this
  have n3 : ‖(ask *ᵥ v) k‖ ^ 2 ≤ (‖v a‖ + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
  rw [total_ask, normSq_eq_norm_sq, normSq_eq_norm_sq, div_add_div _ _ pos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 4 * ‖v a‖ ^ 2 + ‖(ask *ᵥ v) k‖ ^ 2 ≤ 6 * total v := by nlinarith [sq_nonneg (‖v a‖ - r)]
  nlinarith

theorem shares_met : let v : Fin 4 → ℂ := ![3, 1, 1, 1]
    normSq (v 0) / total v = 3 / 4 ∧ normSq ((ask *ᵥ v) 0) / total (ask *ᵥ v) = 3 / 4 := by
  intro v
  have t : total v = 12 := by simp [total, v, Fin.sum_univ_four, normSq_apply]; norm_num
  have q : (ask *ᵥ v) 0 = 6 := by rw [asked]; simp [wave, v, Fin.sum_univ_four]; norm_num
  rw [total_ask, t, q]; constructor <;> simp [v] <;> norm_num

/-! ## 2. Two strips: at which the system is, and the direction of its next hop -/

/-- how far the shares of the two strips differ, not yet divided by the total -/
noncomputable def lean (F : List (Fin 2 → ℂ)) : ℝ := (F.map fun v => normSq (v 0) - normSq (v 1)).sum
/-- the squares of all members -/
noncomputable def all (F : List (Fin 2 → ℂ)) : ℝ := (F.map total).sum
/-- A hop that goes by a question on both strips: what is alike with `(1, w)` goes one way, what is alike with `(1, -w)` goes the other. This is how much more goes the one way than the other -/
noncomputable def drift (w : ℂ) (F : List (Fin 2 → ℂ)) : ℝ :=
  (F.map fun v => (normSq (v 0 + star w * v 1) - normSq (v 0 - star w * v 1)) / 2).sum

/-- **The better it is settled at which strip the system is, the smaller is the drift.** For an ensemble with any members the two add up, squared, to at most the square of the total -/
theorem place_and_drift (w : ℂ) (h : ‖w‖ = 1) (F : List (Fin 2 → ℂ)) : lean F ^ 2 + drift w F ^ 2 ≤ all F ^ 2 := by
  have n : 0 ≤ all F := List.sum_nonneg (by intro x hx; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact total_nonneg v)
  induction F with
  | nil => simp [lean, drift, all]
  | cons v F ih =>
    have n' : 0 ≤ all F := List.sum_nonneg (by intro x hx; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact total_nonneg v)
    have ih := ih n'
    set d := normSq (v 0) - normSq (v 1)
    set e := (normSq (v 0 + star w * v 1) - normSq (v 0 - star w * v 1)) / 2
    have l1 : lean (v :: F) = d + lean F := by simp [lean, d]
    have l2 : drift w (v :: F) = e + drift w F := by simp [drift, e]
    have l3 : all (v :: F) = total v + all F := by simp [all]
    have one : d ^ 2 + e ^ 2 ≤ total v ^ 2 := by
      have he : e = 2 * (v 0 * star (star w * v 1)).re := by
        simp only [e, normSq_add, normSq_sub, Complex.star_def]; ring
      have hb : (v 0 * star (star w * v 1)).re ^ 2 ≤ normSq (v 0) * normSq (v 1) := by
        have := Complex.abs_re_le_norm (v 0 * star (star w * v 1))
        rw [norm_mul, norm_star, norm_mul, norm_star, h, one_mul] at this
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have ht : total v = normSq (v 0) + normSq (v 1) := by simp [total, Fin.sum_univ_two]
      rw [he, ht]; simp only [d]; nlinarith
    have t0 := total_nonneg v
    have cross : d * lean F + e * drift w F ≤ total v * all F := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [sq_nonneg (d * drift w F - e * lean F), mul_le_mul one ih (by positivity) (by positivity)]
    rw [l1, l2, l3]; nlinarith

/-- **Once the strip is determined, nothing of the drift is left,** whatever it was before -/
theorem no_drift_after (w : ℂ) (F : List (Fin 2 → ℂ)) :
    drift w (F.flatMap fun v => [![v 0, 0], ![0, v 1]]) = 0 := by
  induction F with
  | nil => simp [drift]
  | cons v F ih =>
    have : ∀ G H, drift w (G ++ H) = drift w G + drift w H := fun G H => by simp [drift]
    rw [List.flatMap_cons, this, ih]
    simp [drift, normSq_neg]

/-- the amplitudes 2 and 1: the shares differ by three fifths, and the drift is four fifths of the total -/
theorem three_and_four : lean [![2, 1]] = 3 ∧ drift 1 [![2, 1]] = 4 ∧ all [![2, 1]] = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lean, drift, all, total, Fin.sum_univ_two, normSq_apply] <;> norm_num

end Paper50.Bridge.Waves
