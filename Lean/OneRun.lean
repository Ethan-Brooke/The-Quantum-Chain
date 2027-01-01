/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperLast

/-!
**One occupant, running through its places.**
A run is a list of steps and exchanges. After each of them the strips stand somewhere, and that is one moment of the run. `along w` adds up the numbers of all the moments, with none left out and none told from another. No copy of the strips is needed.
1. Closed runs, that bring everything back, can be added, taken away, and moved to any place.
2. With two strips or more that can be exchanged, eight times any table of whole Gaussian numbers is what one closed run adds up to.
3. One strip alone that goes round adds up to nothing.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
open Simple (turn val Step)
local notation "𝔾" => GaussianInt
variable [Movers] {n : ℕ}

/-- the tables of all the moments of a run, added up: one moment after each step or exchange -/
def along : Run n → Matrix (Fin n) (Fin n) ℂ
  | [] => 0
  | s :: u => (1 + along u) * line s

/-- it is what the run's beginnings do, merged: the beginnings that have at least one step -/
theorem along_is (w : Run n) : along w = mat (w.inits.tail) := by
  have go : ∀ w : Run n, 1 + along w = mat w.inits := fun w => by
    induction w with
    | nil => simp [along, mat, mat1]
    | cons s u ih =>
      rw [along, ih, List.inits_cons]
      simp only [mat, List.map_cons, List.sum_cons, List.map_map]
      have a : ∀ L : List (Run n), (L.map mat1).sum * line s = (L.map (mat1 ∘ fun t => s :: t)).sum := fun L => by
        induction L with
        | nil => simp
        | cons v L ih => rw [List.map_cons, List.sum_cons, Matrix.add_mul, ih, List.map_cons, List.sum_cons]; congr 1; simp [mat1]
      rw [a]; simp [mat1]
  have h := go w
  have t : w.inits = [] :: w.inits.tail := by cases w <;> simp
  rw [t] at h; simp only [mat, List.map_cons, List.sum_cons] at h ⊢
  have e : mat1 ([] : Run n) = 1 := by simp [mat1]
  rw [e] at h; exact add_left_cancel h

theorem mat1_two (u v : Run n) : mat1 (u ++ v) = mat1 v * mat1 u := by simp [mat1]

theorem along_two (u v : Run n) : along (u ++ v) = along u + along v * mat1 u := by
  induction u with
  | nil => simp [along, mat1]
  | cons s u ih =>
    have e : mat1 (s :: u) = mat1 u * line s := by simp [mat1]
    rw [List.cons_append, along, ih, along, e, ← Matrix.mul_assoc, ← Matrix.add_mul]; congr 1; abel

/-- a run that brings everything back -/
def Closed (w : Run n) : Prop := mat1 w = 1

/-- what closed runs add up to -/
def Loops (n : ℕ) [Movers] : Set (Matrix (Fin n) (Fin n) ℂ) := {B | ∃ w : Run n, Closed w ∧ along w = B}

theorem loops_add {B C : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ Loops n) (hC : C ∈ Loops n) : B + C ∈ Loops n := by
  obtain ⟨u, cu, rfl⟩ := hB; obtain ⟨v, cv, rfl⟩ := hC
  refine ⟨u ++ v, ?_, ?_⟩
  · rw [Closed, mat1_two, cu, cv, one_mul]
  · rw [along_two, cu, mul_one]

/-- two steps of every strip: the half turn -/
theorem half : ∃ h : Run n, mat1 h = -1 := by
  obtain ⟨h, e⟩ := Simple.turned (Movers.mv n) fun _ => 2
  exact ⟨h, by rw [mat1_is, e]; ext a b; by_cases q : a = b <;> simp [q, I_sq]⟩

/-- **a run can be taken away:** go half round, run, go half round again -/
theorem loops_neg {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ Loops n) : -B ∈ Loops n := by
  obtain ⟨w, c, rfl⟩ := hB; obtain ⟨h, e⟩ := half (n := n)
  refine ⟨h ++ (w ++ h), ?_, ?_⟩
  · rw [Closed, mat1_two, mat1_two, c, e]; simp
  · rw [along_two, along_two, c, e]; simp

/-- every run has a run back -/
theorem run_back (p : Run n) : ∃ q : Run n, mat1 q * mat1 p = 1 := by
  obtain ⟨q, -, h⟩ := (runs n).back p
  exact ⟨q, by rw [h, mat1_unitary]⟩

/-- **a run can be made from any place:** go there, run, come back, and take away the going and the coming -/
theorem loops_from {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ Loops n) (p : Run n) : B * mat1 p ∈ Loops n := by
  obtain ⟨w, c, rfl⟩ := hB; obtain ⟨q, hq⟩ := run_back p
  have a : along (p ++ (w ++ q)) ∈ Loops n := ⟨_, by rw [Closed, mat1_two, mat1_two, c, mul_one, hq], rfl⟩
  have b : along (p ++ q) ∈ Loops n := ⟨_, by rw [Closed, mat1_two, hq], rfl⟩
  have e : along w * mat1 p = along (p ++ (w ++ q)) + -along (p ++ q) := by
    rw [along_two, along_two, along_two p q, c, mul_one, Matrix.add_mul]; abel
  rw [e]; exact loops_add a (loops_neg b)

/-- one strip goes round, and the others stand: that strip adds up to nothing, and each of the others is counted four times -/
theorem one_goes_round (a : Fin n) : (diagonal fun r => if r = a then 0 else 4 : Matrix (Fin n) (Fin n) ℂ) ∈ Loops n := by
  refine ⟨List.replicate 4 (.inl a), ?_, ?_⟩
  · rw [Closed]; simp only [mat1, List.replicate, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, line, Simple.M1, mul_one, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext r; split_ifs <;> simp [← mul_assoc, I_mul_I]
  · simp only [List.replicate, along, line, Simple.M1, add_zero, one_mul, Matrix.add_mul, diagonal_mul_diagonal, diagonal_add]
    congr 1; funext r; split_ifs
    · linear_combination (I ^ 2 + I) * I_sq
    · norm_num

/-- **One run.** With two strips or more that can be exchanged, eight times any table of whole Gaussian numbers is what one closed run adds up to, with every moment counted and counted alike -/
theorem one_occupant (hn : 2 ≤ n) (G : Matrix (Fin n) (Fin n) 𝔾) : ∃ w : Run n, mat1 w = 1 ∧ along w = (8 : ℂ) • cx G := by
  let A : AddSubmonoid (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {B | (8 : ℂ) • B ∈ Loops n}
      zero_mem' := ⟨[], by simp [Closed, mat1], by simp [along]⟩
      add_mem' := fun {B C} hB hC => by have := loops_add hB hC; rwa [← smul_add] at this }
  -- one strip counted eight times, and the others not at all
  have spot : ∀ c : Fin n, (8 : ℂ) • (single c c (1 : ℂ)) ∈ Loops n := fun c => by
    obtain ⟨a, ac⟩ : ∃ a : Fin n, a ≠ c := by
      by_cases h : c = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
      · exact ⟨⟨0, by omega⟩, fun e => h e.symm⟩
    obtain ⟨v, hv⟩ := Simple.turned (Movers.mv n) fun r => if r = c then 2 else 0
    have h := loops_add (one_goes_round a) (loops_neg (loops_from (one_goes_round a) v))
    rw [mat1_is, hv, diagonal_mul_diagonal] at h
    convert h using 1
    ext r s
    by_cases rs : r = s
    · subst rs
      by_cases rc : r = c
      · subst rc; simp [Ne.symm ac, I_sq]; norm_num
      · simp [rc, Ne.symm rc]
    · simp [rs, single_apply]; intro h1 h2; exact absurd (h1.symm.trans h2) rs
  have units : ∀ (a b : Fin n) (k : ℕ), single a b (I ^ k : ℂ) ∈ A := fun a b k => by
    obtain ⟨u, τ, hτ, hu⟩ := Simple.reach (joined n) a b
    obtain ⟨v, hv⟩ := Simple.turned (Movers.mv n) fun _ => k
    have h := loops_from (spot a) (u ++ v)
    rw [mat1_two, mat1_is, mat1_is, hu, hv] at h
    change (8 : ℂ) • single a b (I ^ k : ℂ) ∈ Loops n
    convert h using 1
    rw [Matrix.smul_mul]; congr 1
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single a (fun s _ hs => by simp [single_apply, Ne.symm hs]) (by simp), diagonal_mul, of_apply, single_apply, single_apply]
    by_cases hr : a = r
    · subst hr; simp [hτ, eq_comm]
    · simp [hr]
  have all : cx G ∈ A := by
    rw [matrix_eq_sum_single (cx G)]
    refine A.sum_mem fun r _ => A.sum_mem fun s _ => ?_
    obtain ⟨a, b, c, d, h⟩ := Simple.sum_of_units (G r s)
    rw [cx, map_apply, h, single_add, single_add, single_add]
    simp only [← smul_single]
    exact A.add_mem (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _)) (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _))
  exact all

/-- the same said of the strips themselves: from any reading, one run comes home, and the numbers of all its moments add up to eight times what the table makes of the first -/
theorem one_occupant_reads (hn : 2 ≤ n) (G : Matrix (Fin n) (Fin n) 𝔾) : ∃ w : Run n, (∀ x, run w x = x) ∧ ∀ x, num (w.inits.tail.map fun u => run u x) = (8 : ℂ) • (cx G *ᵥ vec x) := by
  obtain ⟨w, c, h⟩ := one_occupant hn G
  refine ⟨w, fun x => ?_, fun x => ?_⟩
  · have e : vec (run w x) = vec x := by rw [vec_run, c, one_mulVec]
    have one : ∀ p q : Bool × Bool, val p = val q → p = q := by
      rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val, Complex.ext_iff] <;> norm_num
    exact funext fun r => one _ _ (congrFun e r)
  · have g : ∀ L : List (Run n), num (L.map fun u => run u x) = mat L *ᵥ vec x := fun L => by
      induction L with
      | nil => simp [num, mat]
      | cons u L ih =>
        have a : num (run u x :: L.map fun u => run u x) = vec (run u x) + num (L.map fun u => run u x) := by simp [num]
        rw [List.map_cons, a, ih, vec_run, ← add_mulVec]; congr 1
    rw [g, ← along_is, h, smul_mulVec]

/-- **Every superposition is one run of one occupant,** from wherever it stands: the numbers of the moments add up to any whole Gaussian numbers that are asked for, times `8 (1 + i)` -/
theorem every_superposition (hn : 2 ≤ n) (x : Reading n) (v : Fin n → 𝔾) : ∃ w : Run n, (∀ y, run w y = y) ∧ num (w.inits.tail.map fun u => run u x) = (8 * (1 + I) : ℂ) • fun r => GaussianInt.toComplex (v r) := by
  let c : Fin n := ⟨0, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : 𝔾, GaussianInt.toComplex g * val (x c) = 1 + I := by
    have go : ∀ p : Bool × Bool, ∃ g : 𝔾, GaussianInt.toComplex g * val p = 1 + I := by
      rintro ⟨a, b⟩
      cases a <;> cases b
      · exact ⟨⟨-1, 0⟩, by simp [GaussianInt.toComplex_def, val]; ring⟩
      · exact ⟨⟨0, -1⟩, by simp [GaussianInt.toComplex_def, val]; linear_combination -I_sq⟩
      · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def, val]; linear_combination -I_sq⟩
      · exact ⟨⟨1, 0⟩, by simp [GaussianInt.toComplex_def, val]⟩
    exact go _
  obtain ⟨w, h, e⟩ := one_occupant_reads hn (of fun r s => if s = c then v r * g else 0)
  refine ⟨w, h, ?_⟩
  rw [e, mul_smul]; congr 1; funext r
  have q : (cx (of fun r s => if s = c then v r * g else 0) *ᵥ vec x) r = GaussianInt.toComplex (v r) * (GaussianInt.toComplex g * val (x c)) := by
    rw [mulVec, dotProduct, Finset.sum_eq_single c (fun s _ hs => by simp [cx, hs]) (by simp)]
    simp [cx, vec, mul_assoc]
  rw [q, hg]; simp [mul_comm]

/-- **Superpositions made one after another** are still one run of the one occupant, however many they are -/
theorem one_after_another (hn : 2 ≤ n) (L : List (Matrix (Fin n) (Fin n) 𝔾)) : ∃ w : Run n, (∀ x, run w x = x) ∧ ∀ x, num (w.inits.tail.map fun u => run u x) = (8 : ℂ) • ((L.map cx).reverse.prod *ᵥ vec x) := by
  obtain ⟨w, c, h⟩ := one_occupant_reads hn L.reverse.prod
  refine ⟨w, c, fun x => ?_⟩
  rw [h]; congr 2
  rw [← List.map_reverse]
  exact (map_list_prod (GaussianInt.toComplex.mapMatrix) L.reverse)

/-- **One strip alone** that goes round, any number of times, adds up to nothing -/
theorem one_strip_alone (k : ℕ) : along (List.replicate (4 * k) (.inl 0) : Run 1) = 0 := by
  have four : along (List.replicate 4 (.inl 0) : Run 1) = 0 ∧ mat1 (List.replicate 4 (.inl 0) : Run 1) = 1 := by
    have s : (line (.inl 0) : Matrix (Fin 1) (Fin 1) ℂ) = I • 1 := by ext a b; fin_cases a; fin_cases b; simp [line, Simple.M1]
    constructor
    · simp only [List.replicate, along, s, add_zero, one_mul]
      ext a b; fin_cases a; fin_cases b; simp
    · simp only [mat1, List.replicate, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, s]
      ext a b; fin_cases a; fin_cases b; simp [← mul_assoc, I_mul_I]
  induction k with
  | zero => rfl
  | succ k ih => rw [show 4 * (k + 1) = 4 * k + 4 by ring, List.replicate_add, along_two, ih, four.1]; simp

end Minimal.Stages
#print axioms Minimal.Stages.one_occupant_reads
#print axioms Minimal.Stages.every_superposition
#print axioms Minimal.Stages.one_after_another
#print axioms Minimal.Stages.one_strip_alone
#print axioms Minimal.Stages.one_occupant
