/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Twos
import LongRun

/-!
**The rest of what was assumed, from less.**
1. For any number of runs: what is there comes to `∑ r j • U j`, each run in it as often as it is there at all. If each is there as often as any other, that is all of them together, but for a factor.
2. What can be read. If a choice that is brought back can't be told from no choice, then every reading of the bills is a difference of bills, or tells only how many runs there were.
3. Finding which strips. If what leaves the groups alone may be done before or after, and an answer comes only where there is something, then what was there stays and the rest goes.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
variable [Movers] {n k : ℕ}

/-! ## 1. Any number of runs -/

section any
variable {whole : Bool} {u : Fin k → Run n} {p : Finset (Fin k) → ℝ}

/-- the chance that run `j` is there -/
def there (p : Finset (Fin k) → ℝ) (j : Fin k) : ℝ := ∑ C, if j ∈ C then p C else 0

/-- **What is there, every time, is each run as often as it is there at all** -/
theorem as_often_as_there (hn : 0 < n) (a : Account p) (h : NothingLost whole u p) {C : Finset (Fin k)} (hC : 0 < p C) : mat (together u C) = ∑ j, (there p j : ℂ) • mat1 (u j) := by
  have one : ∀ D, (p D : ℂ) • mat (together u D) = (p D : ℂ) • mat (together u C) := fun D => by
    rcases (a.pos D).lt_or_eq with q | q
    · rw [one_table hn h q hC]
    · rw [← q]; simp
  calc mat (together u C) = ((∑ D, p D : ℝ) : ℂ) • mat (together u C) := by rw [a.one]; simp
    _ = ∑ D, (p D : ℂ) • mat (together u D) := by rw [ofReal_sum, Finset.sum_smul]; exact Finset.sum_congr rfl fun D _ => (one D).symm
    _ = ∑ D, ∑ j, ((if j ∈ D then p D else 0 : ℝ) : ℂ) • mat1 (u j) := Finset.sum_congr rfl fun D _ => by
        rw [mat_together, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (¬ · ∈ D)) fun j hj => by rw [if_neg (Finset.mem_filter.1 hj).2]; simp, add_zero]
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [there, ofReal_sum, Finset.sum_smul]

/-- **None there more often than another: then it is all of them together,** but for one factor `r`, which is more than nought -/
theorem all_together (hn : 0 < n) (a : Account p) (h : NothingLost whole u p) {r : ℝ} (alike : ∀ j, there p j = r) : 0 < r ∧ ∀ C, 0 < p C → mat (together u C) = (r : ℂ) • mat (together u Finset.univ) := by
  obtain ⟨C, hC⟩ : ∃ C, 0 < p C := by
    by_contra q; push Not at q
    have := a.one; rw [Finset.sum_eq_zero fun C _ => le_antisymm (q C) (a.pos C)] at this; exact zero_ne_one this
  have all : ∀ C, 0 < p C → mat (together u C) = (r : ℂ) • mat (together u Finset.univ) := fun C hC => by
    rw [as_often_as_there hn a h hC, mat_together, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [alike]
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (not_none hn h hC))
  refine ⟨?_, all⟩
  rw [← alike j]
  exact lt_of_lt_of_le hC ((le_of_eq (if_pos hj).symm).trans (Finset.single_le_sum (f := fun C => if j ∈ C then p C else 0) (fun C _ => by split_ifs; exacts [a.pos C, le_rfl]) (Finset.mem_univ C)))

/-- **If different sets of the runs always come to different things,** and each run is there at some time, then all of them are there every time -/
theorem all_every_time (hn : 0 < n) (a : Account p) (h : NothingLost whole u p) (apart : ∀ C D : Finset (Fin k), mat (together u C) = mat (together u D) → C = D) (some : ∀ j, 0 < there p j) : p Finset.univ = 1 := by
  refine only a _ fun C hC q => hC ?_
  refine Finset.eq_univ_iff_forall.2 fun j => ?_
  obtain ⟨D, -, hD⟩ : ∃ D ∈ Finset.univ, 0 < (if j ∈ D then p D else 0) := by
    by_contra c; push Not at c; exact absurd (some j) (_root_.not_lt.2 (Finset.sum_nonpos c))
  by_cases jD : j ∈ D
  · rw [if_pos jD] at hD; rw [apart C D (one_table hn h q hD)]; exact jD
  · rw [if_neg jD] at hD; exact absurd hD (lt_irrefl _)
end any

/-! ## 2. What can be read -/

/-- a reading: the bills for each question, taken so many times over and added up -/
noncomputable def reading (V : Finset (Fin n × Bool) → ℝ) (c : (Fin n × Bool → Bool) → ℝ) (F : Fam n) : ℝ := ∑ e, c e * Forcing.lotBill V (F.map Forcing.marks) e

/-- the part of a reading that goes by the numbers -/
noncomputable def byNumbers (ε : ℝ) (c : (Fin n × Bool → Bool) → ℝ) (z : Fin n → ℂ) : ℝ := ∑ e, c e * (ε / 2 * ∑ a, ((z a).re * Forcing.sg (e (a, false)) + (z a).im * Forcing.sg (e (a, true))))

theorem reading_is {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (h : ∀ K, V K = ε * K.card) (c : (Fin n × Bool → Bool) → ℝ) (F : Fam n) : reading V c F = ε * n * F.length * ∑ e, c e + byNumbers ε c (num F) := by
  rw [reading, byNumbers, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Forcing.lot_bill h, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, (Paper.net_is_the_amplitude F _).1, (Paper.net_is_the_amplitude F _).2, List.length_map, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [show (∑ a, ((num F a).im * Forcing.sg (e (a, true)) + (num F a).re * Forcing.sg (e (a, false)))) = ∑ a, ((num F a).re * Forcing.sg (e (a, false)) + (num F a).im * Forcing.sg (e (a, true))) from Finset.sum_congr rfl fun a _ => add_comm _ _]
  push_cast; ring

theorem byNumbers_smul (ε : ℝ) (c : (Fin n × Bool → Bool) → ℝ) (t : ℕ) (z : Fin n → ℂ) : byNumbers ε c ((t : ℂ) • z) = t * byNumbers ε c z := by
  rw [byNumbers, byNumbers, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ∑ a, (((((t : ℂ) • z) a).re) * Forcing.sg (e (a, false)) + (((t : ℂ) • z) a).im * Forcing.sg (e (a, true))) = t * ∑ a, ((z a).re * Forcing.sg (e (a, false)) + (z a).im * Forcing.sg (e (a, true))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by simp; ring
  rw [this]; ring

/-- **Only differences.** A choice between runs that are not all one is made and brought back. If a reading can't tell that from no choice, but for one factor, then it is a difference of bills, or it tells nothing but how many runs there were -/
theorem only_differences (hn : 0 < n) {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) (c : (Fin n × Bool → Bool) → ℝ) {R S : Merged n} {t : ℕ} (ht : 1 ≤ t) (back : mat R * mat S = (t : ℂ) • 1)
    (differ : ∃ u ∈ S, ∃ v ∈ S, mat1 u ≠ mat1 v) (l : ℝ) (untold : ∀ F, reading V c (after R (after S F)) = l * reading V c F) : ∑ e, c e = 0 ∨ ∀ F, reading V c F = ε * n * F.length * ∑ e, c e := by
  by_cases c0 : ∑ e, c e = 0
  · exact .inl c0
  refine .inr fun F => ?_
  have big := more_runs hn ht back differ
  have two : ∀ F, ε * n * (R.length * S.length * F.length) * ∑ e, c e + t * byNumbers ε c (num F) = l * (ε * n * F.length * ∑ e, c e + byNumbers ε c (num F)) := fun F => by
    have := untold F
    rw [reading_is h, reading_is h, num_after, num_after, mulVec_mulVec, back, smul_mulVec, one_mulVec, byNumbers_smul, length_after, length_after] at this
    rw [← this]; push_cast; ring
  have z0 : byNumbers ε c (0 : Fin n → ℂ) = 0 := by simp [byNumbers]
  have l0 : l = R.length * S.length := by
    have := two (pad n 1)
    rw [pad_num, z0, pad_length] at this
    have ne : ε * n * 2 * ∑ e, c e ≠ 0 := mul_ne_zero (by positivity) c0
    apply mul_right_cancel₀ ne
    push_cast at this; linarith
  have := two F
  rw [l0] at this
  have bz : ((R.length * S.length : ℝ) - t) * byNumbers ε c (num F) = 0 := by linarith
  have pos : (0 : ℝ) < R.length * S.length - t := by have : (t : ℝ) < (R.length * S.length : ℕ) := by exact_mod_cast big
                                                     push_cast at this; linarith
  rw [reading_is h, (mul_eq_zero.1 bz).resolve_left pos.ne', add_zero]

/-! ## 3. Finding which strips -/

section find
variable {κ : Type} [DecidableEq κ] (γ : Fin n → κ)

/-- a run that keeps each group of strips to itself -/
def KeepsGroups (u : Run n) : Prop := ∀ a b, mat1 u a b ≠ 0 → γ a = γ b

/-- what is on the strips of the group, and nought elsewhere -/
def onGroup (g : κ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun a => if γ a = g then 1 else 0

/-- **What was there stays, and the rest goes.** Let `K` be what an answer `g` leaves. A run that keeps the groups may come before or after, and where nothing is on the strips of `g` the answer leaves nothing. Then `K` keeps what is on the strips of `g`, times one number, and drops the rest -/
theorem what_was_there_stays (g : κ) (K : Matrix (Fin n) (Fin n) ℂ) (before_or_after : ∀ u : Run n, KeepsGroups γ u → K * mat1 u = mat1 u * K) (only_there : ∀ z : Fin n → ℂ, (∀ a, γ a = g → z a = 0) → K *ᵥ z = 0) :
    ∃ c : ℂ, K = c • onGroup γ g := by
  -- a step of one strip: nothing off the diagonal
  have step : ∀ a : Fin n, mat1 ([.inl a] : Run n) = diagonal fun c => if c = a then I else 1 := fun a => by simp [mat1, line, Simple.M1]
  have off : ∀ a b, a ≠ b → K a b = 0 := fun a b ab => by
    have := congrFun (congrFun (before_or_after [.inl b] fun x y hxy => by
      rw [step] at hxy; by_contra q; exact hxy (diagonal_apply_ne _ fun e => q (by rw [e]))) a) b
    rw [step, mul_diagonal, diagonal_mul, if_pos rfl, if_neg ab, one_mul] at this
    have : K a b * (I - 1) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_right fun e => by have := congrArg Complex.im e; simp at this
  -- an exchange in a group: the same all over the group
  have same : ∀ a b, γ a = γ b → K a a = K b b := fun a b ab => by
    by_cases e : a = b
    · rw [e]
    obtain ⟨u, hu⟩ := perm_run (Equiv.swap a b)
    have v : ∀ x y, mat1 u x y = if y = Equiv.swap a b x then 1 else 0 := fun x y => by rw [hu]; simp [perm]
    have := congrFun (congrFun (before_or_after u fun x y hxy => by
      rw [v] at hxy
      have : y = Equiv.swap a b x := by by_contra q; exact hxy (if_neg q)
      rw [this]; rcases eq_or_ne x a with rfl | xa
      · rw [Equiv.swap_apply_left, ab]
      · rcases eq_or_ne x b with rfl | xb
        · rw [Equiv.swap_apply_right, ab]
        · rw [Equiv.swap_apply_of_ne_of_ne xa xb]) a) b
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a (fun c _ hc => by rw [off a c hc.symm, zero_mul]) (by simp), Finset.sum_eq_single b (fun c _ hc => by rw [off c b hc, mul_zero]) (by simp),
      v, Equiv.swap_apply_left, if_pos rfl, mul_one, one_mul] at this
    exact this
  -- nothing there, nothing left
  have none : ∀ a, γ a ≠ g → K a a = 0 := fun a ag => by
    have := congrFun (only_there (Pi.single a 1) fun b hb => Pi.single_eq_of_ne (fun e => ag (by rw [← e]; exact hb)) _) a
    simpa using this
  by_cases ex : ∃ a, γ a = g
  · obtain ⟨a, ha⟩ := ex
    refine ⟨K a a, ?_⟩
    ext x y
    rcases eq_or_ne x y with rfl | xy
    · by_cases xg : γ x = g
      · simp [onGroup, xg, same x a (xg.trans ha.symm)]
      · simp [onGroup, xg, none x xg]
    · simp [onGroup, xy, off x y xy]
  · push Not at ex
    refine ⟨0, ?_⟩
    ext x y
    rcases eq_or_ne x y with rfl | xy
    · simp [none x (ex x)]
    · simp [off x y xy]

/-- and if the answers together leave everything, `N` times over, then the number is of one size for every answer -/
theorem of_one_size [Fintype κ] (K : κ → Matrix (Fin n) (Fin n) ℂ) (c : κ → ℂ) (h : ∀ g, K g = c g • onGroup γ g) (N : ℝ) (all : ∑ g, (K g)ᴴ * K g = (N : ℂ) • 1) (a : Fin n) : normSq (c (γ a)) = N := by
  have := congrFun (congrFun all a) a
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_eq_single (γ a) (fun g _ hg => by
    rw [h, onGroup, conjTranspose_smul, diagonal_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, diagonal_mul_diagonal]; simp [Ne.symm hg]) (by simp)] at this
  rw [h, onGroup, conjTranspose_smul, diagonal_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, diagonal_mul_diagonal] at this
  simp at this
  apply ofReal_injective
  rw [normSq_eq_conj_mul_self]; exact this
end find

end Minimal.Stages
#print axioms Minimal.Stages.all_together
#print axioms Minimal.Stages.all_every_time
#print axioms Minimal.Stages.only_differences
#print axioms Minimal.Stages.what_was_there_stays
#print axioms Minimal.Stages.of_one_size
