/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalStages

set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder

/-!
**How fine the turns are, and that they are of one piece,** on the minimal page.
-/

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self cut cut_near root size_nonneg size_zero)

variable [Movers] {n : ℕ}

/-! ## How many runs a fine turn takes -/

/-- runs that are quarter turns ring by ring, merged -/
theorem mat_tests (e : ℕ → Reading n) (M : ℕ) : mat ((List.range M).map fun j => test (e j)) = diagonal fun s => ∑ j ∈ Finset.range M, I ^ knocks (e j s) := by
  induction M with
  | zero => ext a b; simp [mat, diagonal_apply]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, mat_append, ih, mat_single, mat1_test, diagonal_add]
    congr 1; funext s; rw [Finset.sum_range_succ]

/-- `a` of one kind and then `c` of another -/
theorem two_kinds (a c : ℕ) (p q : Place) : ∑ j ∈ Finset.range (a + c), I ^ knocks (if j < a then p else q) = a * I ^ knocks p + c * I ^ knocks q := by
  rw [Finset.sum_range_add, Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)], Finset.sum_congr (s₁ := Finset.range c) rfl fun j _ => by rw [if_neg (by omega)]]
  simp

/-- **the count.** Take `g + h` for `N`. As many runs as `N² - h² + 2 N h` make `N² + h²` times one turn, and at the rings that are to be let be, `N² + h²` times nothing.
Each run only turns rings by quarters, one way at the rings where `A` holds and one way at the others -/
theorem counted (g h : ℕ) (p q : Place) (A : Fin n → Prop) [DecidablePred A] :
    ∃ S : Merged n, S.length = g ^ 2 + 4 * g * h + 2 * h ^ 2 ∧ (∀ w ∈ S, ∃ o o' : Place, w = test fun s => if A s then o else o') ∧
      mat S = diagonal fun s => if A s then ((g ^ 2 + 2 * g * h : ℕ) : ℂ) * I ^ knocks p + ((2 * g * h + 2 * h ^ 2 : ℕ) : ℂ) * I ^ knocks q else ((g + h) ^ 2 + h ^ 2 : ℕ) := by
  let e : ℕ → Reading n := fun j s => if A s then (if j < g ^ 2 + 2 * g * h then p else q) else if j < g ^ 2 + 3 * g * h + 2 * h ^ 2 then (true, true) else (false, false)
  refine ⟨(List.range (g ^ 2 + 4 * g * h + 2 * h ^ 2)).map fun j => test (e j), by simp, fun w hw => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
    exact ⟨_, _, rfl⟩
  · rw [mat_tests]; congr 1; funext s
    by_cases hs : A s
    · simp only [e, if_pos hs]
      rw [show g ^ 2 + 4 * g * h + 2 * h ^ 2 = (g ^ 2 + 2 * g * h) + (2 * g * h + 2 * h ^ 2) by ring, two_kinds]
    · simp only [e, if_neg hs]
      rw [show g ^ 2 + 4 * g * h + 2 * h ^ 2 = (g ^ 2 + 3 * g * h + 2 * h ^ 2) + g * h by ring, two_kinds]
      simp only [knocks, pow_zero, I_sq]; push_cast; ring

/-- every number of size one is, but for its sign, the square of `1 + t i` over its size, with `t` no more than one -/
theorem half_way (u : ℂ) (hu : ‖u‖ = 1) (h : 0 ≤ u.re) : ∃ t : ℝ, |t| ≤ 1 ∧ u * (1 - t * I) = 1 + t * I := by
  have sq : u.re * u.re + u.im * u.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, hu]; norm_num
  have p : 0 < 1 + u.re := by linarith
  refine ⟨u.im / (1 + u.re), ?_, ?_⟩
  · rw [abs_div, abs_of_pos p, div_le_one p]; exact abs_le_of_sq_le_sq (by nlinarith) p.le
  · have e : (u.im / (1 + u.re)) * (1 + u.re) = u.im := div_mul_cancel₀ _ p.ne'
    set t := u.im / (1 + u.re)
    have one : u.re + u.im * t = 1 := mul_left_cancel₀ p.ne' (by linear_combination u.im * e + sq)
    apply Complex.ext <;> simp <;> linarith

/-- a turn asked, met to `1 / N` by a whole-number half angle -/
theorem met (u : ℂ) (hu : ‖u‖ = 1) (h : 0 ≤ u.re) (N : ℕ) (hN : 1 ≤ N) : ∃ k : ℤ, |k| ≤ N ∧ ‖((N : ℂ) + k * I) ^ 2 / ((N ^ 2 + k ^ 2 : ℝ) : ℂ) - u‖ ≤ 1 / N := by
  obtain ⟨t, ht, e⟩ := half_way u hu h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have near : |(N : ℝ) * t - _root_.round ((N : ℝ) * t)| ≤ 1 / 2 := abs_sub_round _
  have big : |(N : ℝ) * t| ≤ N := by rw [abs_mul, abs_of_pos hN']; nlinarith
  generalize _root_.round (N * t) = k at near
  refine ⟨k, ?_, ?_⟩
  · have : |(k : ℝ)| < N + 1 := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (N * t)
      rw [abs_sub_comm] at near; linarith
    have : (|k| : ℤ) < N + 1 := by exact_mod_cast this
    omega
  · have d0 : (N : ℂ) - k * I ≠ 0 := fun h => by have := congrArg re h; simp at this; omega
    have d1 : (1 : ℂ) - t * I ≠ 0 := fun h => by have := congrArg re h; simp at this
    have q : ((N ^ 2 + k ^ 2 : ℝ) : ℂ) = ((N : ℂ) + k * I) * (N - k * I) := by push_cast; linear_combination (k : ℂ) ^ 2 * I_sq
    have d2 : (N : ℂ) + k * I ≠ 0 := fun h => by have := congrArg re h; simp at this; omega
    have u_is : u = (1 + t * I) / (1 - t * I) := by rw [eq_div_iff d1]; exact e
    have diff : ((N : ℂ) + k * I) ^ 2 / ((N ^ 2 + k ^ 2 : ℝ) : ℂ) - u = (2 * I * ((k - N * t : ℝ) : ℂ)) / ((N - k * I) * (1 - t * I)) := by
      rw [q, u_is, pow_two, mul_div_mul_left _ _ d2, div_sub_div _ _ d0 d1]; congr 1; push_cast; ring
    have big1 : ∀ (x y : ℝ), 0 < x → x ≤ ‖(x : ℂ) - y * I‖ := fun x y hx => by
      have := abs_re_le_norm ((x : ℂ) - y * I); simp [abs_of_pos hx] at this; exact this
    have b1 := big1 N k hN'; have b2 := big1 1 t one_pos
    push_cast at b1 b2
    rw [diff, norm_div, norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_sub_comm, show ‖(2 : ℂ)‖ = 2 by simp, mul_one]
    have hpos : (N : ℝ) ≤ ‖(N : ℂ) - k * I‖ * ‖(1 : ℂ) - t * I‖ := by nlinarith [norm_nonneg ((N : ℂ) - k * I)]
    rw [div_le_div_iff₀ (by linarith) hN']
    nlinarith

/-- **as fine as asked, and how many runs it takes.** Any turn of size one is met to `1 / N` by a turn that at most `2 N²` runs make, each of them quarter turns and no more.
It can be made of all the rings together, or of any one ring with the others let be -/
theorem as_fine (u : ℂ) (hu : ‖u‖ = 1) (N : ℕ) (hN : 1 ≤ N) : ∃ (L : ℕ) (z : ℂ), 1 ≤ L ∧ L ≤ 2 * N ^ 2 ∧ ‖z‖ = 1 ∧ ‖z - u‖ ≤ 1 / N ∧
    (∃ S : Merged n, S.length ≤ 2 * N ^ 2 ∧ mat S = (L : ℂ) • z • 1 ∧ ∀ w ∈ S, ∃ k : ℕ, mat1 w = I ^ k • 1) ∧
    ∀ r : Fin n, ∃ S : Merged n, S.length ≤ 2 * N ^ 2 ∧ mat S = (L : ℂ) • turnOne r z ∧ ∀ w ∈ S, ∃ e : Reading n, w = test e := by
  -- the sign
  obtain ⟨σ, v, hσ, hv, hre, e⟩ : ∃ (σ : Bool) (v : ℂ), u = (if σ then 1 else -1) * v ∧ ‖v‖ = 1 ∧ 0 ≤ v.re ∧ True := by
    rcases le_total 0 u.re with h | h
    · exact ⟨true, u, by simp, hu, h, trivial⟩
    · exact ⟨false, -u, by simp, by rw [norm_neg, hu], by simpa using h, trivial⟩
  obtain ⟨k, hk, near⟩ := met v hv hre N hN
  obtain ⟨g, hg⟩ : ∃ g : ℕ, N = g + k.natAbs := ⟨N - k.natAbs, (Nat.sub_add_cancel (by zify; exact hk)).symm⟩
  set h := k.natAbs with hh
  -- the two quarter turns
  let p : Place := if σ then (true, true) else (false, false)
  let q : Place := if σ then (if 0 ≤ k then (true, false) else (false, true)) else if 0 ≤ k then (false, true) else (true, false)
  have hp : I ^ knocks p = if σ then 1 else -1 := by cases σ <;> simp [p, knocks]
  have hq : (h : ℂ) * I ^ knocks q = (if σ then 1 else -1) * (k * I) := by
    have hk' : (h : ℂ) = if 0 ≤ k then (k : ℂ) else -k := by
      split
      · have : ((h : ℤ) : ℂ) = k := by congr 1; omega
        simpa using this
      · have : ((h : ℤ) : ℂ) = ((-k : ℤ) : ℂ) := by congr 1; omega
        simpa using this
    have i3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    rw [hk']; cases σ <;> by_cases h0 : 0 ≤ k <;> simp [q, h0, knocks, i3]
  have hkk : (h : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
    have : ((h : ℤ) : ℂ) ^ 2 = (k : ℂ) ^ 2 := by rw [hh]; exact_mod_cast Int.natAbs_sq k
    simpa using this
  have hkr : (h : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
    have : ((h : ℤ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by rw [hh]; exact_mod_cast Int.natAbs_sq k
    simpa using this
  let L := (g + h) ^ 2 + h ^ 2
  have hL : 1 ≤ L := by have : 1 ≤ (g + h) ^ 2 := Nat.one_le_pow _ _ (by omega); simp only [L]; omega
  have LL : ((N ^ 2 + k ^ 2 : ℝ) : ℂ) = (L : ℂ) := by simp only [L]; rw [hg]; push_cast; rw [hkk]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  let z : ℂ := (if σ then 1 else -1) * (((N : ℂ) + k * I) ^ 2 / ((N ^ 2 + k ^ 2 : ℝ) : ℂ))
  have sum : ((g ^ 2 + 2 * g * h : ℕ) : ℂ) * I ^ knocks p + ((2 * g * h + 2 * h ^ 2 : ℕ) : ℂ) * I ^ knocks q = L * z := by
    have a : ((2 * g * h + 2 * h ^ 2 : ℕ) : ℂ) * I ^ knocks q = 2 * (g + h) * (h * I ^ knocks q) := by push_cast; ring
    rw [a, hq, hp]
    have b : (L : ℂ) * z = (if σ then 1 else -1) * ((N : ℂ) + k * I) ^ 2 := by simp only [z]; rw [LL]; field_simp
    rw [b, hg]; push_cast
    linear_combination (-(if σ then (1 : ℂ) else -1)) * (k : ℂ) ^ 2 * I_sq - (if σ then (1 : ℂ) else -1) * hkk
  have hz : ‖z‖ = 1 := by
    have s1 : ‖(if σ then (1 : ℂ) else -1)‖ = 1 := by cases σ <;> simp
    have s2 : ‖(N : ℂ) + k * I‖ ^ 2 = N ^ 2 + k ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
    have s3 : (0 : ℝ) < N ^ 2 + k ^ 2 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                            positivity
    simp only [z]; rw [norm_mul, s1, one_mul, norm_div, norm_pow, s2, norm_real, Real.norm_eq_abs, abs_of_pos s3, div_self s3.ne']
  have le : g ^ 2 + 4 * g * h + 2 * h ^ 2 ≤ 2 * N ^ 2 := by rw [hg]; nlinarith [sq_nonneg g]
  refine ⟨L, z, hL, by simp only [L]; rw [hg]; nlinarith [Nat.zero_le (g * h), sq_nonneg g], hz, ?_, ?_, fun r => ?_⟩
  · simp only [z]; rw [hσ, ← mul_sub, norm_mul, show ‖(if σ then (1 : ℂ) else -1)‖ = 1 by cases σ <;> simp, one_mul]; exact near
  · obtain ⟨S, h1, h2, h3⟩ := counted (n := n) g h p q fun _ => True
    refine ⟨S, h1 ▸ le, ?_, fun w hw => ?_⟩
    · rw [h3]; simp only [if_true]; rw [sum, smul_smul, smul_one_eq_diagonal]
    · obtain ⟨o, o', rfl⟩ := h2 w hw
      exact ⟨knocks o, by rw [mat1_test]; simp [smul_one_eq_diagonal]⟩
  · obtain ⟨S, h1, h2, h3⟩ := counted g h p q fun s => s = r
    refine ⟨S, h1 ▸ le, ?_, fun w hw => by obtain ⟨o, o', h⟩ := h2 w hw; exact ⟨_, h⟩⟩
    rw [h3, turnOne, ← diagonal_smul]; congr 1; funext s
    by_cases hs : s = r
    · subst hs; simp only [if_true, Pi.smul_apply, Function.update_self, smul_eq_mul]; exact sum
    · simp only [if_neg hs, Pi.smul_apply, Function.update_of_ne hs, Pi.one_apply, smul_eq_mul, mul_one]; rfl

/-- a column of a unitary matrix has size one -/
theorem column (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (r : Fin n) : ∑ a, normSq (V a r) = 1 := by
  have := congrArg re (congrFun (congrFun hV r) r)
  simp only [mul_apply, conjTranspose_apply, one_apply_eq, one_re, re_sum] at this
  rw [← this]; exact Finset.sum_congr rfl fun a _ => by rw [star_def, mul_comm, mul_conj, ofReal_re]

/-- **and no finer.** A loop is no longer than it has runs. If it turns a ring at all, it turns it by at least the root of two over its length, and so
by at least the root of two over how many runs it has -/
theorem no_finer (r : Fin n) (S : Merged n) (L : ℕ) (hL : 1 ≤ L) (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (h : mat S = (L : ℂ) • V)
    (z : ℂ) (hz : V *ᵥ Pi.single r 1 = z • Pi.single r 1) : L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have col : ∀ a, V a r = z * (Pi.single r 1 : Fin n → ℂ) a := fun a => by have := congrFun hz a; simpa using this
  have at_r : V r r = z := by rw [col]; simp
  have sz : normSq z = 1 := by
    have := column V hV r
    rwa [Finset.sum_eq_single r (fun a _ ha => by rw [col, Pi.single_eq_of_ne ha]; simp) (by simp), at_r] at this
  have nz : ‖z‖ = 1 := by rw [normSq_eq_norm_sq] at sz; exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp sz
  have e : mat S r r = L * z := by rw [h, Matrix.smul_apply, at_r, smul_eq_mul]
  have long : ∀ S : Merged n, ‖mat S r r‖ ≤ S.length := fun S => by
    induction S with
    | nil => simp [mat]
    | cons u S ih =>
      have one : ‖mat1 u r r‖ ≤ 1 := by
        have a := column (mat1 u) (mat1_unitary u) r
        have b : normSq (mat1 u r r) ≤ 1 := a ▸ Finset.single_le_sum (f := fun a => normSq (mat1 u a r)) (fun _ _ => normSq_nonneg _) (Finset.mem_univ r)
        rw [normSq_eq_norm_sq] at b; exact (sq_le_one_iff₀ (norm_nonneg _)).mp b
      rw [show mat (u :: S) = mat1 u + mat S by simp [mat], Matrix.add_apply, List.length_cons]
      push_cast; exact (norm_add_le _ _).trans (by linarith)
  have le : L ≤ S.length := by
    have := long S; rw [e, norm_mul, nz, mul_one, norm_natCast] at this; exact_mod_cast this
  refine ⟨le, fun h1 => ?_⟩
  obtain ⟨G, hG⟩ := mat_whole S
  rw [← hG, map_apply] at e
  have re_ : (((G r r).re : ℤ) : ℝ) = L * z.re := by rw [GaussianInt.intCast_re, e, ← ofReal_natCast, re_ofReal_mul]
  have sq : z.re * z.re + z.im * z.im = 1 := by rw [← normSq_apply]; exact sz
  have lt : z.re < 1 := by
    rcases lt_or_ge z.re 1 with h' | h'
    · exact h'
    · have him : z.im = 0 := by nlinarith [mul_self_nonneg z.im]
      have hre : z.re = 1 := by nlinarith [mul_self_nonneg z.im]
      exact absurd (Complex.ext (by simpa using hre) (by simpa using him)) h1
  have a : (((G r r).re : ℤ) : ℝ) ≤ L - 1 := by
    have : (((G r r).re : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by rw [re_]; push_cast; nlinarith
    have := Int.lt_iff_add_one_le.mp (Int.cast_lt.mp this)
    have : (((G r r).re + 1 : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) := Int.cast_le.mpr this
    push_cast at this; linarith
  have off : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by rw [← normSq_eq_norm_sq, normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; linarith
  have first : 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 := by rw [off, div_le_iff₀ hL']; rw [re_] at a; nlinarith
  exact ⟨first, (div_le_div_of_nonneg_left (by norm_num) hL' (by exact_mod_cast le)).trans first⟩

/-- **the two bounds meet.** At most `2 N²` runs meet every turn asked to `1 / N`, and no loop of as many turns a ring by less than `1 / N`, unless it does not turn it -/
theorem bounds_meet (N : ℕ) (hN : 1 ≤ N) (r : Fin n) (S : Merged n) (hS : S.length ≤ 2 * N ^ 2) (L : ℕ) (hL : 1 ≤ L) (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (h : mat S = (L : ℂ) • V)
    (z : ℂ) (hz : V *ᵥ Pi.single r 1 = z • Pi.single r 1) (h1 : z ≠ 1) : 1 / (N : ℝ) ≤ ‖z - 1‖ := by
  obtain ⟨le, b⟩ := no_finer r S L hL V hV h z hz
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have s0 : (0 : ℝ) < S.length := by exact_mod_cast (by omega : 0 < S.length)
  have s1 : (S.length : ℝ) ≤ 2 * N ^ 2 := by exact_mod_cast hS
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine le_trans ?_ (b h1).2
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) s0]; linarith

/-- **and it cannot be bettered by more than a half.** For every `N` there is a turn that no loop of `2 N²` runs or fewer meets nearer than `1 / (2 N)` -/
theorem no_better (N : ℕ) (hN : 1 ≤ N) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ (r : Fin n) (S : Merged n), S.length ≤ 2 * N ^ 2 → ∀ L : ℕ, 1 ≤ L → ∀ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ * V = 1 → mat S = (L : ℂ) • V →
    ∀ z : ℂ, V *ᵥ Pi.single r 1 = z • Pi.single r 1 → 1 / (2 * N : ℝ) ≤ ‖z - u‖ := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set e : ℝ := 1 / (2 * N) with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; linarith
  -- a turn that stands `1 / (2 N)` off from none
  have s : 0 ≤ 1 - (1 - e ^ 2 / 2) ^ 2 := by
    have : 1 - (1 - e ^ 2 / 2) ^ 2 = e ^ 2 / 2 * (2 - e ^ 2 / 2) := by ring
    have h : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  let u : ℂ := ⟨1 - e ^ 2 / 2, Real.sqrt (1 - (1 - e ^ 2 / 2) ^ 2)⟩
  have hu : ‖u‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp ?_
    rw [← normSq_eq_norm_sq, normSq_apply]; simp only [u]; rw [Real.mul_self_sqrt s]; ring
  have off : ‖u - 1‖ = e := by
    refine (pow_left_inj₀ (norm_nonneg _) e0.le two_ne_zero).mp ?_
    rw [← normSq_eq_norm_sq, normSq_apply]; simp only [u, sub_re, sub_im, one_re, one_im, sub_zero]; rw [Real.mul_self_sqrt s]; ring
  refine ⟨u, hu, fun r S hS L hL V hV h z hz => ?_⟩
  by_cases h1 : z = 1
  · rw [h1, norm_sub_rev, off]
  · have a := bounds_meet N hN r S hS L hL V hV h z hz h1
    have b : ‖z - 1‖ ≤ ‖z - u‖ + ‖u - 1‖ := by have := norm_add_le (z - u) (u - 1); rwa [sub_add_sub_cancel] at this
    have c : 1 / (N : ℝ) = 2 * e := by rw [he]; field_simp
    rw [off] at b; linarith

/-! ## Of one piece -/

/-- the circle is joined by paths, and has no end of points -/
theorem circle_paths : IsPathConnected (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨1, by simp, fun {z} hz => ?_⟩
  have h : ‖z‖ = 1 := by simpa using hz
  refine JoinedIn.ofLine (f := fun t : ℝ => exp ((t * z.arg : ℝ) * I)) (Continuous.continuousOn (by fun_prop)) (by simp) ?_ ?_
  · have := norm_mul_exp_arg_mul_I z; rw [h] at this; simpa using this
  · rintro _ ⟨t, -, rfl⟩; exact mem_sphere_zero_iff_norm.mpr (norm_exp_ofReal_mul_I _)

theorem circle_infinite : (Metric.sphere (0 : ℂ) 1).Infinite := by
  refine Set.infinite_of_injOn_mapsTo (s := Set.Ioc (-Real.pi) Real.pi) (f := fun t : ℝ => (Circle.exp t : ℂ)) (fun a ha b hb h => ?_) (fun t _ => by simp) (Set.Ioc_infinite (by linarith [Real.pi_pos]))
  simp only [Circle.coe_exp] at h
  have := exp_inj_of_neg_pi_lt_of_le_pi (by simpa using ha.1) (by simpa using ha.2) (by simpa using hb.1) (by simpa using hb.2) h
  exact_mod_cast mul_right_cancel₀ I_ne_zero this

/-- the unitary matrices are joined by paths -/
theorem one_piece (n : ℕ) : IsPathConnected {V : Matrix (Fin n) (Fin n) ℂ | Vᴴ * V = 1} := by
  set U := {V : Matrix (Fin n) (Fin n) ℂ | Vᴴ * V = 1} with hU
  -- where no vector goes to its opposite, along Cayley's form
  have good : ∀ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ * V = 1 → (1 + V).det ≠ 0 → JoinedIn U 1 V := fun V hV h => by
    obtain ⟨A, hA, rfl⟩ := cay_back V hV h
    have skew : ∀ t : ℝ, ((t : ℂ) • A)ᴴ = -((t : ℂ) • A) := fun t => by rw [conjTranspose_smul, hA, star_def, conj_ofReal, smul_neg]
    refine JoinedIn.ofLine (f := fun t : ℝ => cay ((t : ℂ) • A)) (Continuous.continuousOn ?_) (by simp [cay]) (by simp) ?_
    · have c : Continuous fun t : ℝ => (t : ℂ) • A := continuous_ofReal.smul continuous_const
      have d := (continuous_const.add c : Continuous fun t : ℝ => 1 + (t : ℂ) • A)
      simp only [cay, Matrix.inv_def, Ring.inverse_eq_inv']
      exact (continuous_const.sub c).mul ((d.matrix_det.inv₀ fun t => skew_det _ (skew t)).smul d.matrix_adjugate)
    · rintro _ ⟨t, -, rfl⟩; exact cay_unitary _ (skew t)
  refine ⟨1, by simp [hU], fun {V} hV => ?_⟩
  -- a turn of the whole brings every one there
  obtain ⟨w, hw, hd⟩ : ∃ w ∈ Metric.sphere (0 : ℂ) 1, (scalar (Fin n) w - -V).det ≠ 0 := by
    obtain ⟨w, hw, h⟩ := circle_infinite.exists_notMem_finset (-V).charpoly.roots.toFinset
    refine ⟨w, hw, fun h' => h ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly]; exact h'
  have w1 : ‖w‖ = 1 := by simpa using hw
  have w0 : w ≠ 0 := fun h => by rw [h] at w1; simp at w1
  have turned : ∀ v ∈ Metric.sphere (0 : ℂ) 1, v • V ∈ U := fun v hv => by
    have : star v * v = 1 := by rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv]; simp
    show (v • V)ᴴ * (v • V) = 1
    rw [conjTranspose_smul, smul_mul_smul_comm, this, one_smul]; exact hV
  have wi : w⁻¹ ∈ Metric.sphere (0 : ℂ) 1 := by simp [w1]
  have a := good (w⁻¹ • V) (turned _ wi) (by
    have : scalar (Fin n) w - -V = w • (1 + w⁻¹ • V) := by rw [smul_add, smul_smul, mul_inv_cancel₀ w0, one_smul, sub_neg_eq_add, smul_one_eq_diagonal]; rfl
    rw [this, det_smul] at hd; exact right_ne_zero_of_mul hd)
  have b : JoinedIn U (w⁻¹ • V) ((1 : ℂ) • V) := ((circle_paths.joinedIn _ wi 1 (by simp)).map (f := fun v : ℂ => v • V) (continuous_id.smul continuous_const)).mono (by rintro _ ⟨v, hv, rfl⟩; exact turned v hv)
  rw [one_smul] at b; exact a.trans b

/-- **the turns are of one piece.** What they come near to is joined by paths, for each ring and for all together.
And any turn is reached from nothing by turns, each as near the last as asked -/
theorem of_one_piece (n : ℕ) : (∀ r : Fin n, IsPathConnected (closure {z : ℂ | ∃ V ∈ turns n, V *ᵥ Pi.single r 1 = z • Pi.single r 1})) ∧ IsPathConnected (closure (turns n)) ∧
    ∀ V ∈ turns n, ∀ d : ℝ, 0 < d → ∃ (N : ℕ) (c : ℕ → Matrix (Fin n) (Fin n) ℂ), c 0 = 1 ∧ c N = V ∧ (∀ k, c k ∈ turns n) ∧ ∀ k < N, ∀ i j, ‖c (k + 1) i j - c k i j‖ < d := by
  refine ⟨fun r => ?_, by rw [whole_unitary]; exact one_piece n, fun V hV d hd => ?_⟩
  · have : closure {z : ℂ | ∃ V ∈ turns n, V *ᵥ Pi.single r 1 = z • Pi.single r 1} = Metric.sphere 0 1 := by
      refine subset_antisymm (closure_minimal ?_ Metric.isClosed_sphere) ?_
      · rintro z ⟨V, ⟨hV, -⟩, e⟩
        have col : ∀ a, V a r = z * (Pi.single r 1 : Fin n → ℂ) a := fun a => by have := congrFun e a; simpa using this
        have := column V hV r
        rw [Finset.sum_eq_single r (fun a _ ha => by rw [col, Pi.single_eq_of_ne ha]; simp) (by simp), col, Pi.single_eq_same, mul_one, normSq_eq_norm_sq] at this
        exact mem_sphere_zero_iff_norm.mpr ((pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp this)
      · rw [← (the_turn n).circle_one r]
        refine closure_mono ?_
        rintro z ⟨hz, S, L, hL, h⟩
        refine ⟨turnOne r z, ⟨?_, S, L, hL, h⟩, ?_⟩
        · rw [turnOne, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
          by_cases e : a = r
          · subst e; simp only [Pi.star_apply, Function.update_self]; rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, hz]; simp
          · simp [e]
        · rw [turnOne, diagonal_mulVec_single]; funext a; by_cases e : a = r
          · subst e; simp
          · simp [e]
    rw [this]; exact circle_paths
  · have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
    obtain ⟨γ, hγ⟩ := (one_piece n).joinedIn 1 (by simp) V hV.1
    -- the path, as a map to numbers in places, goes slowly on short stretches
    let f : unitInterval → Fin n → Fin n → ℂ := fun t => γ t
    have uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous γ.continuous
    obtain ⟨e, he, small⟩ := Metric.uniformContinuous_iff.mp uc (d / 3) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt he
    let at_ : ℕ → unitInterval := fun k => Set.projIcc 0 1 zero_le_one (k / (N + 1 : ℝ))
    have near : ∀ t, ∃ W ∈ turns n, ∀ i j, ‖W i j - γ t i j‖ < d / 3 := fun t => by
      have m : γ t ∈ closure (turns n) := by rw [whole_unitary]; exact hγ t
      obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.mp m
      have ev : ∀ᶠ k in atTop, ∀ i j, ‖x k i j - γ t i j‖ < d / 3 := by
        refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
        have := Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j) (d / 3) (by positivity)
        simpa [dist_eq_norm] using this
      obtain ⟨k, hk⟩ := ev.exists
      exact ⟨x k, hx k, hk⟩
    choose W hW near using near
    have at0 : γ (at_ 0) = 1 := by have : at_ 0 = 0 := by simp [at_]
                                   rw [this]; exact γ.source
    have at1 : γ (at_ (N + 1)) = V := by
      have : at_ (N + 1) = 1 := by simp only [at_]; push_cast; rw [div_self (by positivity)]; simp
      rw [this]; exact γ.target
    let c : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => if k = 0 then 1 else if k = N + 1 then V else W (at_ k)
    have close : ∀ k, ∀ i j, ‖c k i j - γ (at_ k) i j‖ < d / 3 := fun k i j => by
      simp only [c]
      split
      · next h => subst h; rw [at0, sub_self, norm_zero]; positivity
      · split
        · next h => subst h; rw [at1, sub_self, norm_zero]; positivity
        · exact near _ i j
    refine ⟨N + 1, c, by simp [c], by simp [c], fun k => ?_, fun k _ i j => ?_⟩
    · simp only [c]
      split
      · exact ⟨by simp, [[]], 1, le_refl 1, by rw [show mat ([[]] : Merged n) = 1 from mat_nothing]; simp⟩
      · split
        · exact hV
        · exact hW _
    · have step : ‖γ (at_ (k + 1)) i j - γ (at_ k) i j‖ < d / 3 := by
        have : dist (at_ (k + 1)) (at_ k) < e := by
          refine lt_of_le_of_lt ((Set.abs_projIcc_sub_projIcc zero_le_one).trans ?_) hN
          push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
        have := (dist_pi_lt_iff (by positivity)).mp ((dist_pi_lt_iff (by positivity)).mp (small this) i) j
        rwa [dist_eq_norm] at this
      have a := close (k + 1) i j
      have b := close k i j
      rw [← norm_neg, neg_sub] at b
      calc ‖c (k + 1) i j - c k i j‖ = ‖(c (k + 1) i j - γ (at_ (k + 1)) i j) + (γ (at_ (k + 1)) i j - γ (at_ k) i j) + (γ (at_ k) i j - c k i j)‖ := by congr 1; ring
        _ ≤ _ := norm_add₃_le
        _ < d := by linarith

end Minimal.Stages
