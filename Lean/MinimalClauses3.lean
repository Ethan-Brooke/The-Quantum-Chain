/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalClauses2

/-!
**The chain's K3, clause by clause, on the minimal page.** The names of the clauses are the chain's own, and none is left out.

Four of them are proved here first: how fine the turns are, that they are of one piece, the rate along loops, and a loop done as one run on a larger page.
-/

set_option autoImplicit false

open Matrix hiding vec
open Complex Filter Topology
open scoped ComplexOrder Kronecker

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self cut cut_near root size_nonneg size_zero sum_of_units)

variable [Movers] {k m n : ℕ}

/-! ## 1. A loop, and its turn -/

/-- **a loop:** runs merged that, done and then taken back, or taken back and then done, are `L` times `L` times nothing, for all that any question tells -/
def Loop (L : ℕ) (S : Merged n) : Prop :=
  1 ≤ L ∧ Same (andThen S (S.map goBack)) (List.replicate (L * L) []) ∧ Same (andThen (S.map goBack) S) (List.replicate (L * L) [])

/-- its turn -/
noncomputable def turnOf (L : ℕ) (S : Merged n) : Matrix (Fin n) (Fin n) ℂ := (L : ℂ)⁻¹ • mat S

/-- the turns that loops make -/
def loopTurns (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {V | ∃ (L : ℕ) (S : Merged n), Loop L S ∧ turnOf L S = V}

/-- the signed count of ring `r`'s first output over a family -/
def first (r : Fin n) (F : Fam n) : ℤ := count F (r, false)

/-- `j` copies of runs merged -/
def copies (j : ℕ) (S : Merged n) : Merged n := (List.replicate j S).flatten

omit [Movers] in
theorem star_two : star (1 + I : ℂ) * (1 + I) = 2 := by simp [mul_add, add_mul]; ring_nf

theorem mat_backs (S : Merged n) : mat (S.map goBack) = (mat S)ᴴ := by
  induction S with
  | nil => simp [mat]
  | cons u S ih => rw [List.map_cons, mat_cons, mat_cons, ih, conjTranspose_add, goBack_is u]

theorem mat_copies (j : ℕ) (S : Merged n) : mat (copies j S) = (j : ℂ) • mat S := by
  induction j with
  | zero => simp [copies, mat]
  | succ j ih => rw [copies, List.replicate_succ, List.flatten_cons, mat_append, ← copies, ih]; push_cast; rw [add_smul, one_smul, add_comm]

/-! ## 2. The circle and the unitary group, as what settles -/

/-- the table of a turn: what it scores, one reading tested by one -/
noncomputable def table (V : Matrix (Fin n) (Fin n) ℂ) (e x : Reading n) : ℝ := form (vec x) (vec e) V

omit [Movers] in
theorem table_to {s : ℕ → Matrix (Fin n) (Fin n) ℂ} {V : Matrix (Fin n) (Fin n) ℂ} (h : Tendsto s atTop (𝓝 V)) (e x : Reading n) : Tendsto (fun j => table (s j) e x) atTop (𝓝 (table V e x)) := by
  have c : Continuous fun V : Matrix (Fin n) (Fin n) ℂ => table V e x := by
    unfold table form
    exact (continuous_re.comp (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))).div_const _
  exact (c.tendsto V).comp h

theorem table_tells {V W : Matrix (Fin n) (Fin n) ℂ} (h : ∀ e x : Reading n, table V e x = table W e x) : V = W :=
  tell _ _ fun e x => by have := h e x; simp only [table, form] at this; linarith

/-- the circle as the rotations of a real pair -/
noncomputable def circle_is_the_rotations : Circle ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    · rw [Matrix.det_fin_two_of]; linarith⟩
  invFun A := ⟨⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩, by
    have a := (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
    have b := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 a) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at b
    refine mem_sphere_zero_iff_norm.2 ?_
    have : Complex.normSq ⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩ = 1 := by rw [Complex.normSq_mk]; exact b
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩ : ℂ)]⟩
  left_inv z := by apply Circle.ext; apply Complex.ext <;> simp
  right_inv A := by
    have a := Matrix.mem_specialOrthogonalGroup_iff.1 A.2
    have o := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 a.1
    have d := a.2
    have b := congrFun (congrFun o 0) 0
    have c := congrFun (congrFun o 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at b c
    rw [Matrix.det_fin_two] at d
    set M := (A : Matrix (Fin 2) (Fin 2) ℝ)
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · show -M 1 0 = M 0 1
      linear_combination (M 0 1) * b - M 0 0 * c + M 1 0 * d
    · show M 0 0 = M 1 1
      linear_combination (M 1 1) * b - M 1 0 * c - M 0 0 * d
  map_mul' z w := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- sequences of turns that settle, told apart by their tables, are the unitary group -/
def AllSettled (n : ℕ) (H : Subgroup (unitaryGroup (Fin n) ℂ)) : Prop :=
  ∃ (K : Subgroup (ℕ → H)) (φ : K →* unitaryGroup (Fin n) ℂ), (∀ s : ℕ → H, s ∈ K ↔ ∃ g, Tendsto (fun j => (s j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 g)) ∧
    (∀ s : K, Tendsto (fun j => (s.1 j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 (φ s))) ∧ Nonempty ((K ⧸ φ.ker) ≃* unitaryGroup (Fin n) ℂ) ∧
    ∀ s t : K, φ s = φ t ↔ ∀ e x : Reading n, Tendsto (fun j => table ((s.1 j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) e x - table ((t.1 j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) e x) atTop (𝓝 0)

/-- a map of the numbers that keeps a ring to itself -/
def Keeps (r : Fin n) (V : Matrix (Fin n) (Fin n) ℂ) : Prop := ∃ c : ℂ, V *ᵥ Pi.single r 1 = c • Pi.single r 1

/-- those that keep one ring are `SO(2)`, told apart by that ring's signed counts -/
def RingKept (n : ℕ) (r : Fin n) (H : Subgroup (unitaryGroup (Fin n) ℂ)) : Prop :=
  ∃ (K : Subgroup (ℕ → H)) (φ : K →* Circle), (∀ s : ℕ → H, s ∈ K ↔ (∀ j, Keeps r ((s j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) ∧ ∃ g, Tendsto (fun j => (s j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 g)) ∧
    (∀ s : K, ∃ g : unitaryGroup (Fin n) ℂ, Tendsto (fun j => (s.1 j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 g) ∧ (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single r 1 = (φ s : ℂ) • Pi.single r 1) ∧
    Nonempty ((K ⧸ φ.ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
    ∀ s : K, s ∈ φ.ker ↔ ∀ F : Fam n, Tendsto (fun j => ((((s.1 j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ num F) r).re) atTop (𝓝 (first r F : ℝ))

/-- those that turn one ring and nothing else are `SO(2)` too, told apart by their tables -/
def RingAlone (n : ℕ) (r : Fin n) : Prop :=
  ∃ H : Subgroup Circle, (∀ z : Circle, z ∈ H ↔ turnOne r (z : ℂ) ∈ loopTurns n) ∧
    ∃ (K : Subgroup (ℕ → H)) (φ : K →* Circle), (∀ s : ℕ → H, s ∈ K ↔ ∃ g, Tendsto (fun j => (s j : Circle)) atTop (𝓝 g)) ∧ (∀ s : K, Tendsto (fun j => (s.1 j : Circle)) atTop (𝓝 (φ s))) ∧
      Nonempty ((K ⧸ φ.ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      ∀ s : K, s ∈ φ.ker ↔ ∀ e x : Reading n, Tendsto (fun j => table (turnOne r ((s.1 j : Circle) : ℂ)) e x - table 1 e x) atTop (𝓝 0)

/-! ## 3. Rings for every member, and the reference turned -/

/-- `M` copies of a reading, side by side on a page with `n` rings for each -/
def many (M : ℕ) (x : Reading n) : Reading (M * n) := fun a => x (finProdFinEquiv.symm a).2
/-- the readings that stand side by side there -/
def members (M : ℕ) (z : Reading (M * n)) : Fam n := (List.finRange M).map fun k r => z (finProdFinEquiv (k, r))

/-- a run, done at one block of rings and nowhere else, is a run -/
theorem at_block (M : ℕ) (k : Fin M) (u : Run n) : ∃ W : Run (M * n), ∀ (z : Reading (M * n)) (i : Fin M) (r : Fin n),
    run W z (finProdFinEquiv (i, r)) = if i = k then run u (fun r => z (finProdFinEquiv (k, r))) r else z (finProdFinEquiv (i, r)) := by
  induction u with
  | nil => exact ⟨[], fun z i r => by split_ifs with h; exacts [by rw [h]; rfl, rfl]⟩
  | cons s u ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨V, hV⟩ : ∃ V : Run (M * n), ∀ (z : Reading (M * n)) (i : Fin M) (r : Fin n),
        run V z (finProdFinEquiv (i, r)) = if i = k then step (Movers.mv n) s (fun r => z (finProdFinEquiv (k, r))) r else z (finProdFinEquiv (i, r)) := by
      rcases s with q | j
      · refine ⟨[.inl (finProdFinEquiv (k, q))], fun z i r => ?_⟩
        show (if finProdFinEquiv (i, r) = finProdFinEquiv (k, q) then turn (z (finProdFinEquiv (i, r))) else z (finProdFinEquiv (i, r))) = _
        by_cases h : i = k
        · subst h; simp [step]
        · simp [h]
      · let τ : Equiv.Perm (Fin (M * n)) := finProdFinEquiv.symm.trans ((Equiv.prodShear (Equiv.refl (Fin M)) fun i => if i = k then Movers.mv n j else Equiv.refl _).trans finProdFinEquiv)
        obtain ⟨V, hV⟩ := every_move_is_a_run τ
        refine ⟨V, fun z i r => ?_⟩
        rw [hV]; show z (τ (finProdFinEquiv (i, r))) = _
        have : τ (finProdFinEquiv (i, r)) = finProdFinEquiv (i, (if i = k then Movers.mv n j else Equiv.refl _) r) := by simp [τ]
        rw [this]; split_ifs with h
        · subst h; rfl
        · rfl
    refine ⟨V ++ W, fun z i r => ?_⟩
    rw [run_append, hW]
    split_ifs with h
    · subst h
      have : (fun r => run V z (finProdFinEquiv (i, r))) = step (Movers.mv n) s fun r => z (finProdFinEquiv (i, r)) := funext fun r => by rw [hV, if_pos rfl]
      rw [this]; rfl
    · rw [hV, if_neg h]

/-- **runs side by side are one run** -/
theorem side_by_side (S : Merged n) : ∃ W : Run (S.length * n), ∀ (z : Reading (S.length * n)) (i : Fin S.length) (r : Fin n),
    run W z (finProdFinEquiv (i, r)) = run (S.get i) (fun r => z (finProdFinEquiv (i, r))) r := by
  choose W hW using fun i : Fin S.length => at_block S.length i (S.get i)
  have go : ∀ l : List (Fin S.length), l.Nodup → ∀ (z : Reading (S.length * n)) (i : Fin S.length) (r : Fin n),
      run (l.flatMap W) z (finProdFinEquiv (i, r)) = if i ∈ l then run (S.get i) (fun r => z (finProdFinEquiv (i, r))) r else z (finProdFinEquiv (i, r)) := fun l => by
    induction l with
    | nil => exact fun _ z i r => rfl
    | cons a l ih =>
      intro nd z i r
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons, run_append, ih h2]
      by_cases hi : i = a
      · subst hi; rw [if_neg h1, if_pos List.mem_cons_self, hW, if_pos rfl]
      · have same : (fun r => run (W a) z (finProdFinEquiv (i, r))) = fun r => z (finProdFinEquiv (i, r)) := funext fun r => by rw [hW, if_neg hi]
        simp only [List.mem_cons, hi, false_or, same, hW, if_false]
  exact ⟨(List.finRange S.length).flatMap W, fun z i r => by rw [go _ (List.nodup_finRange _), if_pos (List.mem_finRange i)]⟩

/-- the reference turned `a` times, and every other ring `b` times -/
def turnBoth (n a b : ℕ) : Run (n + 1) := List.replicate a (.inl 0) ++ (List.replicate b ((List.finRange n).map fun r => .inl r.succ)).flatten
/-- pages so turned, one after another for every `a` of `A` and `b` of `B` -/
def bothTurned (A B : List ℕ) (F : List (Page n)) : List (Page n) := A.flatMap fun a => B.flatMap fun b => F.map (left ((turnBoth n a b).map .hold))

theorem turnBoth_does (a b : ℕ) (x : Bits (n + 1)) : run (turnBoth n a b) x 0 = turn^[a] (x 0) ∧ ∀ r : Fin n, run (turnBoth n a b) x r.succ = turn^[b] (x r.succ) := by
  have one : ∀ a (x : Bits (n + 1)), run (List.replicate a (.inl 0)) x = Function.update x 0 (turn^[a] (x 0)) := fun a => by
    induction a with
    | zero => exact fun x => by simp [run, steps]
    | succ a ih =>
      intro x
      rw [List.replicate_succ, show run (Sum.inl (0 : Fin (n + 1)) :: List.replicate a (.inl 0)) x = run (List.replicate a (.inl 0)) (step (Movers.mv (n + 1)) (.inl 0) x) from rfl, ih, Function.iterate_succ_apply]
      funext c; by_cases h : c = 0
      · subst h; simp [step]
      · simp [step, h]
  have go : ∀ (l : List (Fin n)), l.Nodup → ∀ x : Bits (n + 1), run (l.map fun r => .inl r.succ) x 0 = x 0 ∧ ∀ r : Fin n, run (l.map fun r => .inl r.succ) x r.succ = if r ∈ l then turn (x r.succ) else x r.succ := fun l => by
    induction l with
    | nil => exact fun _ x => ⟨rfl, fun r => rfl⟩
    | cons c l ih =>
      intro nd x
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
      obtain ⟨i1, i2⟩ := ih h2 (step (Movers.mv (n + 1)) (.inl c.succ) x)
      refine ⟨i1.trans (show (if (0 : Fin (n + 1)) = c.succ then turn (x 0) else x 0) = x 0 from if_neg (Fin.succ_ne_zero c).symm), fun r => (i2 r).trans ?_⟩
      show (if r ∈ l then turn (if r.succ = c.succ then turn (x r.succ) else x r.succ) else if r.succ = c.succ then turn (x r.succ) else x r.succ) = _
      by_cases h : r = c
      · subst h; simp [h1]
      · simp [h]
  have all : ∀ b (x : Bits (n + 1)), run (List.replicate b ((List.finRange n).map fun r => (.inl r.succ : Step (n + 1) (Movers.many (n + 1))))).flatten x 0 = x 0 ∧
      ∀ r : Fin n, run (List.replicate b ((List.finRange n).map fun r => (.inl r.succ : Step (n + 1) (Movers.many (n + 1))))).flatten x r.succ = turn^[b] (x r.succ) := fun b => by
    induction b with
    | zero => exact fun x => ⟨rfl, fun r => rfl⟩
    | succ b ih =>
      intro x
      obtain ⟨g1, g2⟩ := go (List.finRange n) (List.nodup_finRange n) x
      rw [List.replicate_succ, List.flatten_cons, run_append]
      refine ⟨(ih _).1.trans g1, fun r => ((ih _).2 r).trans ?_⟩
      rw [g2, if_pos (List.mem_finRange r), Function.iterate_succ_apply]
  rw [turnBoth, run_append, one]
  exact ⟨(all b _).1.trans (Function.update_self ..), fun r => ((all b _).2 r).trans (by rw [Function.update_of_ne (Fin.succ_ne_zero r)])⟩

/-- turned so, a page reads as turned `b` times on and `a` times back -/
theorem vec_both (a b : ℕ) (P : Page n) (h : P.book = ∅) : vec (left ((turnBoth n a b).map .hold) P).reads = (star ((I : ℂ) ^ a) * I ^ b) • vec P.reads := by
  have t : ∀ (a b : ℕ) (r p : Place), told (turn^[a] r) (turn^[b] p) = turn^[3 * a + b] (told r p) := by
    have on : ∀ (b : ℕ) (r p : Place), told r (turn^[b] p) = turn^[b] (told r p) := fun b => by
      induction b with
      | zero => exact fun _ _ => rfl
      | succ b ih => intro r p; rw [Function.iterate_succ_apply, ih, told_turn, Function.iterate_succ_apply]
    have back : ∀ (a : ℕ) (r p : Place), told (turn^[a] r) p = turn^[3 * a] (told r p) := fun a => by
      induction a with
      | zero => exact fun _ _ => rfl
      | succ a ih => intro r p; rw [Function.iterate_succ_apply, ih, show 3 * (a + 1) = 3 * a + 3 by ring, Function.iterate_add_apply]; congr 1; revert r p; decide
    intro a b r p; rw [on, back, ← Function.iterate_add_apply, Nat.add_comm]
  rw [left, lines_go _ P h]
  funext r
  show val (told (run (turnBoth n a b) P.ring 0) (run (turnBoth n a b) P.ring r.succ)) = _
  rw [(turnBoth_does a b P.ring).1, (turnBoth_does a b P.ring).2, t, val_ons, Pi.smul_apply, smul_eq_mul, pow_add, pow_mul, show (I : ℂ) ^ 3 = star I by rw [pow_succ, I_sq]; simp, star_pow]; rfl

theorem num_both (A B : List ℕ) (F : List (Page n)) (h : ∀ P ∈ F, P.book = ∅) :
    num ((bothTurned A B F).map Page.reads) = (star (A.map fun a => (I : ℂ) ^ a).sum * (B.map fun b => (I : ℂ) ^ b).sum) • num (F.map Page.reads) := by
  have one : ∀ a b, num ((F.map (left ((turnBoth n a b).map .hold))).map Page.reads) = (star ((I : ℂ) ^ a) * I ^ b) • num (F.map Page.reads) := fun a b => by
    induction F with
    | nil => simp [num]
    | cons P F ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, show ∀ (x : Reading n) (l : Fam n), num (x :: l) = vec x + num l from fun x l => by simp [num], ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ), vec_both a b P (h P List.mem_cons_self),
        show ∀ (x : Reading n) (l : Fam n), num (x :: l) = vec x + num l from fun x l => by simp [num], smul_add]
  have two : ∀ a, num ((B.flatMap fun b => F.map (left ((turnBoth n a b).map .hold))).map Page.reads) = (star ((I : ℂ) ^ a) * (B.map fun b => (I : ℂ) ^ b).sum) • num (F.map Page.reads) := fun a => by
    induction B with
    | nil => simp [num]
    | cons b B ih => rw [List.flatMap_cons, List.map_append, num_append, one, ih, List.map_cons, List.sum_cons, ← add_smul, mul_add]
  unfold bothTurned
  induction A with
  | nil => simp [num]
  | cons a A ih => rw [List.flatMap_cons, List.map_append, num_append, two, ih, List.map_cons, List.sum_cons, star_add, ← add_smul, add_mul]

/-! ## 4. The clauses -/

/-- the common knock among formal sums of runs: it goes with all of them, done twice it is less nothing, and it reads as `i` -/
theorem the_knock_in_sums (n : ℕ) : (∀ c : Run n →₀ ℝ, c.mapDomain (· ++ knock n) - c.mapDomain (knock n ++ ·) ∈ null n) ∧ Finsupp.single (knock n ++ knock n) 1 + Finsupp.single [] 1 ∈ null n ∧
    Finsupp.single (goBack (knock n)) 1 + Finsupp.single (knock n) 1 ∈ null n ∧ ∀ c : Run n →₀ ℝ, ((c.mapDomain (knock n ++ ·)).sum fun u a => a • mat1 u) = I • c.sum fun u a => a • mat1 u := by
  have tell := (clauses2 n).every_matrix.2
  have read : ∀ (f : Run n → Run n) (hf : ∀ u, mat1 (f u) = I • mat1 u) (c : Run n →₀ ℝ), ((c.mapDomain f).sum fun u a => a • mat1 u) = I • c.sum fun u a => a • mat1 u := fun f hf c => by
    rw [Finsupp.sum_mapDomain_index (h := fun (u : Run n) (a : ℝ) => a • mat1 u) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun u _ => by rw [hf, smul_comm]
  have r1 := read (· ++ knock n) fun u => by rw [mat1_append, mat1_knock, Matrix.smul_mul, Matrix.one_mul]
  have r2 := read (knock n ++ ·) fun u => by rw [mat1_append, mat1_knock, Matrix.mul_smul, Matrix.mul_one]
  have two : ∀ u v : Run n, ((Finsupp.single u (1 : ℝ) + Finsupp.single v 1).sum fun u a => a • mat1 u) = mat1 u + mat1 v := fun u v => by
    rw [Finsupp.sum_add_index' (h := fun (u : Run n) (a : ℝ) => a • mat1 u) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), Finsupp.sum_single_index (h := fun (u : Run n) (a : ℝ) => a • mat1 u) (zero_smul _ _), Finsupp.sum_single_index (h := fun (u : Run n) (a : ℝ) => a • mat1 u) (zero_smul _ _), one_smul, one_smul]
  refine ⟨fun c => (tell _).1 ?_, (tell _).1 ?_, (tell _).1 ?_, r2⟩
  · rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), r1, r2, sub_self]
  · rw [two, mat1_append, mat1_knock, mat1_nil, Matrix.smul_mul, Matrix.one_mul, smul_smul, I_mul_I, neg_one_smul, neg_add_cancel]
  · rw [two, goBack_is, mat1_knock, conjTranspose_smul, conjTranspose_one, ← add_smul]; simp

/-- **the chain's K3,** clause by clause -/
structure Clauses3 (n : ℕ) : Prop where
  loops : ∀ (L : ℕ) (S : Merged n), Loop L S ↔ 1 ≤ L ∧ (mat S)ᴴ * mat S = ((L : ℂ) * L) • 1
  there_and_back : ∀ (u : Run n) (x : Reading n), run (goBack u) (run u x) = x ∧ run u (run (goBack u) x) = x
  a_group : ∃ H : Subgroup (unitaryGroup (Fin n) ℂ), (∀ V : unitaryGroup (Fin n) ℂ, V ∈ H ↔ (V : Matrix (Fin n) (Fin n) ℂ) ∈ loopTurns n) ∧
    ∀ V ∈ loopTurns n, ∃ V' : unitaryGroup (Fin n) ℂ, (V' : Matrix (Fin n) (Fin n) ℂ) = V
  back_is : ∀ (L : ℕ) (S : Merged n), Loop L S → turnOf L (S.map goBack) = (turnOf L S)ᴴ ∧ turnOf L (S.map goBack) * turnOf L S = 1 ∧ turnOf L S * turnOf L (S.map goBack) = 1 ∧
    (∀ x y : Fin n → ℂ, form (turnOf L S *ᵥ x) (turnOf L S *ᵥ y) 1 = form x y 1) ∧ ∀ x y : Fin n → ℂ, form (turnOf L S *ᵥ x) y 1 = form x (turnOf L (S.map goBack) *ᵥ y) 1
  faithful : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < form x x 1
  rate : ∀ (r : Fin n) (F : Fam n), (first r (after [knock n] F) : ℝ) = (I * num F r).re ∧
    HasDerivAt (fun t : ℝ => (exp (t * I) * num F r).re) (first r (after [knock n] F)) 0 ∧ (num F r).re = first r F
  two_counts : ∀ r : Fin n, (∀ F F' : Fam n, num F r = num F' r ↔ first r F = first r F' ∧ first r (after [knock n] F) = first r (after [knock n] F')) ∧
    ∃ x y : Reading n, first r [x] = first r [y] ∧ first r (after [knock n] [x]) ≠ first r (after [knock n] [y])
  one_alone_is_seen : 2 ≤ n → ∀ (r : Fin n) (z : ℂ), z ≠ 1 → ∀ (L : ℕ) (S : Merged n), Loop L S → turnOf L S = turnOne r z →
    ∃ (F : Fam n) (u : Run n), oneShare 1 [u] (after S F) ≠ oneShare 1 [u] F
  one_turn : ∀ (L L' : ℕ) (S S' : Merged n), 1 ≤ L → 1 ≤ L' → (turnOf L S = turnOf L' S' ↔ Same (copies L' S) (copies L S'))
  near_all : (∀ r : Fin n, closure {z : ℂ | ∃ V ∈ loopTurns n, V *ᵥ Pi.single r 1 = z • Pi.single r 1} = Metric.sphere 0 1 ∧ closure {z : ℂ | turnOne r z ∈ loopTurns n} = Metric.sphere 0 1) ∧
    closure (loopTurns n) = {V : Matrix (Fin n) (Fin n) ℂ | Vᴴ * V = 1} ∧ ∀ j : ℕ, 1 ≤ j → ((3 + 4 * I) / 5 : ℂ) ^ j ≠ 1
  of_one_piece : (∀ r : Fin n, IsPathConnected (closure {z : ℂ | ∃ V ∈ loopTurns n, V *ᵥ Pi.single r 1 = z • Pi.single r 1})) ∧ IsPathConnected (closure (loopTurns n)) ∧
    ∀ V ∈ loopTurns n, ∀ d : ℝ, 0 < d → ∃ (N : ℕ) (c : ℕ → Matrix (Fin n) (Fin n) ℂ), c 0 = 1 ∧ c N = V ∧ (∀ j, c j ∈ loopTurns n) ∧ ∀ j < N, ∀ i i', ‖c (j + 1) i i' - c j i i'‖ < d
  carried_over : ∀ (r s : Fin n) (L : ℕ) (S : Merged n), Loop L S → ∀ c : ℂ, turnOf L S *ᵥ Pi.single r 1 = c • Pi.single s 1 →
    ∀ z : ℂ, turnOf L S * turnOne r z * turnOf L (S.map goBack) = turnOne s z
  common_goes_with_all : (∀ (z : ℂ) (L : ℕ) (Z : Merged n), turnOf L Z = z • 1 → 1 ≤ L → ∀ S : Merged n, Same (andThen S Z) (andThen Z S)) ∧
    ∀ (u : Run n) (x : Reading n), run u (run (knock n) x) = run (knock n) (run u x)
  the_knock : mat1 (knock n) = I • 1 ∧ (∀ u : Run n, Same [(u ++ knock n)] [(knock n ++ u)]) ∧ Same [(knock n ++ knock n), []] [] ∧ Same [goBack (knock n), knock n] [] ∧ (∀ u : Run n, mat1 ((u ++ knock n)) = I • mat1 u) ∧
    -- and of every formal sum of runs
    (∀ c : Run n →₀ ℝ, c.mapDomain (· ++ knock n) - c.mapDomain (knock n ++ ·) ∈ null n) ∧ Finsupp.single (knock n ++ knock n) 1 + Finsupp.single [] 1 ∈ null n ∧
    Finsupp.single (goBack (knock n)) 1 + Finsupp.single (knock n) 1 ∈ null n ∧ ∀ c : Run n →₀ ℝ, ((c.mapDomain (knock n ++ ·)).sum fun u a => a • mat1 u) = I • c.sum fun u a => a • mat1 u
  generated : Algebra.adjoin ℝ (Set.range (mat1 (n := n))) = ⊤
  common_turn : 1 ≤ n → ∀ (z : ℂ) (L : ℕ) (S : Merged n), Loop L S → turnOf L S = z • 1 →
    (∀ N : ℕ, 1 ≤ N → ∀ F : Fam n, num F ≠ 0 → ∀ Q : Merged n, oneShare N Q (after S F) = oneShare N Q F) ∧
    (z ≠ 1 → ∃ e x : Reading n, scores [e] S [x] ≠ scores [e] (List.replicate L []) [x])
  a_table : ∀ (L : ℕ) (S : Merged n) (e x : Reading n), form (vec x) (vec e) (turnOf L S) = scores [e] S [x] / L
  /-- **the circle, exactly.** Sequences of turns that settle, told apart by the tables of their scores, are the unitary group. Those that keep one ring are `SO(2)`, told apart by that ring's signed counts.
  Those that turn one ring and nothing else are `SO(2)` too, told apart by their tables -/
  settled : (∃ H : Subgroup (unitaryGroup (Fin n) ℂ), (∀ V : unitaryGroup (Fin n) ℂ, V ∈ H ↔ (V : Matrix (Fin n) (Fin n) ℂ) ∈ loopTurns n) ∧ AllSettled n H ∧ ∀ r : Fin n, RingKept n r H) ∧ ∀ r : Fin n, RingAlone n r
  how_fine : (∀ u : ℂ, ‖u‖ = 1 → ∀ N : ℕ, 1 ≤ N → ∃ (L : ℕ) (S : Merged n) (z : ℂ), Loop L S ∧ turnOf L S = z • 1 ∧ ‖z - u‖ ≤ 2 / N ∧ S.length ≤ 2 * N ^ 2 ∧ L ≤ 2 * N ^ 2 ∧
      ∀ w ∈ S, ∃ j : ℕ, mat1 w = I ^ j • 1) ∧
    ∀ (r : Fin n) (L : ℕ) (S : Merged n), Loop L S → ∀ z : ℂ, turnOf L S *ᵥ Pi.single r 1 = z • Pi.single r 1 →
      L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2)
  rate_along_loops : ∀ r : Fin n, (∀ j : ℕ, ∃ V ∈ loopTurns n, V = (((j : ℂ) + I) ^ 2 / ((j : ℂ) ^ 2 + 1)) • 1) ∧
    (∀ F : Fam n, Tendsto (fun j : ℕ => (j : ℝ) / 2 * ((((j : ℂ) + I) ^ 2 / ((j : ℂ) ^ 2 + 1) * num F r).re - first r F)) atTop (𝓝 (first r (after [knock n] F)))) ∧
    ∃ F F' : Fam n, first r F = 0 ∧ first r F' = 0 ∧ first r (after [knock n] F) = -2 ∧ first r (after [knock n] F') = 2
  /-- **a loop is one run of a page with rings for every member,** and that run taken back is the loop taken back. Lines of the larger page do both, and draw nothing -/
  one_run : ∀ (L : ℕ) (S : Merged n), Loop L S → ∃ W : Run (S.length * n), ∀ x : Reading n, members S.length (run W (many S.length x)) = after S [x] ∧ members S.length (run (goBack W) (many S.length x)) = after (S.map goBack) [x] ∧
    ∀ P : Page (S.length * n), P.book = ∅ → P.reads = many S.length x → ∀ V ∈ [W, goBack W], Goes ((linesFor V).map .hold) P ∧ (left ((linesFor V).map .hold) P).reads = run V P.reads ∧ (left ((linesFor V).map .hold) P).book = ∅
  /-- with the reference's own line crossed too, no score sees it exactly when reference and data are turned alike -/
  reference_turned : 1 ≤ n → ∀ (L₀ L : ℕ), 1 ≤ L₀ → 1 ≤ L → ∀ z₀ z : ℂ, ‖z₀‖ = 1 → ‖z‖ = 1 → ∀ A B : List ℕ, (A.map fun a => (I : ℂ) ^ a).sum = L₀ * z₀ → (B.map fun b => (I : ℂ) ^ b).sum = L * z →
    ((∀ (F : List (Page n)), (∀ P ∈ F, P.book = ∅) → ∀ (E : Fam n) (S : Merged n), scores E S ((bothTurned A B F).map Page.reads) = scores E S ((List.replicate (L₀ * L) (F.map Page.reads)).flatten)) ↔ z = z₀)

/-- **a loop is runs merged whose matrix is so many times a unitary one** -/
theorem loop_iff (L : ℕ) (S : Merged n) : Loop L S ↔ 1 ≤ L ∧ (mat S)ᴴ * mat S = ((L : ℂ) * L) • 1 := by
  rw [Loop, same_iff, same_iff, mat_andThen, mat_andThen, mat_backs, mat_nothings]; push_cast
  refine and_congr_right fun hL => ⟨fun e => e.1, fun e => ⟨e, ?_⟩⟩
  have ne : ((L : ℂ) * L) ≠ 0 := by have : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
                                    exact mul_ne_zero this this
  have : (((L : ℂ) * L)⁻¹ • (mat S)ᴴ) * mat S = 1 := by rw [Matrix.smul_mul, e, smul_smul, inv_mul_cancel₀ ne, one_smul]
  have := mul_eq_one_comm.mp this
  rw [Matrix.mul_smul] at this
  rw [← this, smul_smul, mul_inv_cancel₀ ne, one_smul]

theorem loop_unitary {L : ℕ} {S : Merged n} (l : Loop L S) : (turnOf L S)ᴴ * turnOf L S = 1 := by
  obtain ⟨hL, e⟩ := (loop_iff L S).mp l
  have ne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [turnOf, conjTranspose_smul, smul_mul_smul_comm, e, smul_smul, star_inv₀, star_natCast, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero ne ne), one_smul]

/-- **the turns that loops make are the turns there are,** no more and no fewer -/
theorem loopTurns_eq : loopTurns n = turns n := by
  ext V; constructor
  · rintro ⟨L, S, l, rfl⟩
    have ne : (L : ℂ) ≠ 0 := by have := l.1; exact_mod_cast (by omega : L ≠ 0)
    exact ⟨loop_unitary l, S, L, l.1, by rw [turnOf, smul_smul, mul_inv_cancel₀ ne, one_smul]⟩
  · rintro ⟨hV, S, L, hL, e⟩
    have ne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    refine ⟨L, S, (loop_iff L S).mpr ⟨hL, ?_⟩, by rw [turnOf, e, smul_smul, inv_mul_cancel₀ ne, one_smul]⟩
    rw [e, conjTranspose_smul, smul_mul_smul_comm, hV, star_natCast]

/-- three and four over five never come home -/
theorem never_home (j : ℕ) (hj : 1 ≤ j) : ((3 + 4 * I) / 5 : ℂ) ^ j ≠ 1 := by
  have key : ∀ j : ℕ, ∃ w : GaussianInt, (⟨3, 4⟩ : GaussianInt) ^ (j + 1) = ⟨3, 4⟩ + 5 * w := fun j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨⟨-2, 4⟩ + w * ⟨3, 4⟩, by rw [pow_succ, hw]; apply Zsqrtd.ext <;> simp <;> ring⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨w, hw⟩ := key i
  intro h
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (by norm_num))] at h
  have e : (⟨3, 4⟩ : GaussianInt) ^ (i + 1) = 5 ^ (i + 1) := by
    apply GaussianInt.toComplex_injective
    rw [map_pow, map_pow, show GaussianInt.toComplex ⟨3, 4⟩ = 3 + 4 * I by simp [GaussianInt.toComplex_def], h]; congr 1; exact (map_ofNat GaussianInt.toComplex 5).symm
  rw [e, pow_succ] at hw
  have := congrArg Zsqrtd.re hw
  have r5 : ∀ z : GaussianInt, (z * 5).re = 5 * z.re := fun z => by rw [show (5 : GaussianInt) = ⟨5, 0⟩ by rfl]; simp; ring
  rw [r5, Zsqrtd.re_add, mul_comm 5 w, r5] at this
  simp only at this
  omega

theorem column_of (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (r : Fin n) (z : ℂ) (h : V *ᵥ Pi.single r 1 = z • Pi.single r 1) : ‖z‖ = 1 := by
  have e := congrArg (fun w => star w ⬝ᵥ w) h
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at e
  have : z * star z = 1 := by simpa [mul_comm] using e.symm
  rw [star_def, mul_conj, normSq_eq_norm_sq] at this
  have : ‖z‖ ^ 2 = 1 := by exact_mod_cast this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp this

theorem turnOne_unitary (r : Fin n) (z : ℂ) (hz : ‖z‖ = 1) : (turnOne r z)ᴴ * turnOne r z = 1 := by
  rw [turnOne, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
  by_cases e : a = r
  · subst e; simp only [Pi.star_apply, Function.update_self, star_def]
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hz]; simp
  · simp [e]

theorem turnOne_single (r : Fin n) (z : ℂ) : turnOne r z *ᵥ Pi.single r 1 = z • Pi.single r (1 : ℂ) := by
  funext a; rw [turnOne, mulVec_diagonal]; by_cases e : a = r
  · subst e; simp
  · simp [e]

theorem turnOne_mem (r : Fin n) (z : ℂ) : turnOne r z ∈ loopTurns n ↔ Turn z (turnOne r z) := by
  rw [loopTurns_eq]
  exact ⟨fun h => ⟨column_of _ h.1 r z (turnOne_single r z), h.2⟩, fun h => ⟨turnOne_unitary r z h.1, h.2⟩⟩

theorem near_circle (r : Fin n) : closure {z : ℂ | ∃ V ∈ loopTurns n, V *ᵥ Pi.single r 1 = z • Pi.single r 1} = Metric.sphere 0 1 := by
  refine subset_antisymm (closure_minimal ?_ Metric.isClosed_sphere) ?_
  · rintro z ⟨V, hV, e⟩; rw [loopTurns_eq] at hV; exact mem_sphere_zero_iff_norm.mpr (column_of V hV.1 r z e)
  · rw [← (the_turn n).circle_one r]
    refine closure_mono fun z hz => ⟨turnOne r z, (turnOne_mem r z).mpr hz, turnOne_single r z⟩

/-- **how fine, from below:** a loop has at least as many runs as it is long, and turns a ring by no less than the root of two over that -/
theorem no_finer_loop (r : Fin n) (L : ℕ) (S : Merged n) (l : Loop L S) (z : ℂ) (hz : turnOf L S *ᵥ Pi.single r 1 = z • Pi.single r 1) :
    L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2) := by
  have ne : (L : ℂ) ≠ 0 := by have := l.1; exact_mod_cast (by omega : L ≠ 0)
  exact no_finer r S L l.1 _ (loop_unitary l) (by rw [turnOf, smul_smul, mul_inv_cancel₀ ne, one_smul]) z hz

theorem first_knock (r : Fin n) (F : Fam n) : (first r (after [knock n] F) : ℝ) = (I * num F r).re := by
  rw [first, ← num_re, num_after, mat_single, mat1_knock, smul_mulVec, one_mulVec]; rfl

/-! ### What settles -/

omit [Movers] in
/-- a unitary map that keeps a ring to itself keeps its row too -/
theorem keeps_row {V : Matrix (Fin n) (Fin n) ℂ} (hV : Vᴴ * V = 1) {r : Fin n} {c : ℂ} (h : V *ᵥ Pi.single r 1 = c • Pi.single r 1) (v : Fin n → ℂ) : (V *ᵥ v) r = c * v r := by
  have hc : c * star c = 1 := by
    have e := congrArg (fun w => star w ⬝ᵥ w) h
    simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at e
    simpa [mul_comm] using e.symm
  have back : Vᴴ *ᵥ Pi.single r 1 = star c • (Pi.single r 1 : Fin n → ℂ) := by
    have := congrArg (fun w => star c • (Vᴴ *ᵥ w)) h
    simp only [mulVec_mulVec, hV, one_mulVec, mulVec_smul, smul_smul] at this
    rw [mul_comm (star c) c, hc, one_smul] at this; exact this.symm
  have := congrArg (fun w => star w ⬝ᵥ v) back
  simp only [star_mulVec, conjTranspose_conjTranspose, star_smul, star_star, smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul] at this
  simpa using this

omit [Movers] in
theorem unitary_is (V : unitaryGroup (Fin n) ℂ) : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact (Unitary.mem_iff.mp V.2).1

omit [Movers] in
theorem keeps_corner {V : Matrix (Fin n) (Fin n) ℂ} {r : Fin n} (h : Keeps r V) : V *ᵥ Pi.single r 1 = V r r • Pi.single r 1 := by
  obtain ⟨c, hc⟩ := h
  have : V r r = c := by have := congrFun hc r; simpa using this
  rw [this, hc]

theorem all_settled (H : Subgroup (unitaryGroup (Fin n) ℂ)) (hH : ∀ V : unitaryGroup (Fin n) ℂ, V ∈ H ↔ (V : Matrix (Fin n) (Fin n) ℂ) ∈ turns n) : AllSettled n H := by
  obtain ⟨H', hH', K, φ, hK, lim, iso⟩ := the_unitary_group n
  have e : H' = H := by ext V; rw [hH', hH]
  subst e
  refine ⟨K, φ, hK, lim, iso, fun s t => ⟨fun h e x => ?_, fun h => Subtype.ext (table_tells fun e x => ?_)⟩⟩
  · have a := table_to ((continuous_subtype_val.tendsto _).comp (lim s)) e x
    have b := table_to ((continuous_subtype_val.tendsto _).comp (lim t)) e x
    have := a.sub b; rw [h, sub_self] at this; exact this
  · have a := table_to ((continuous_subtype_val.tendsto _).comp (lim s)) e x
    have b := table_to ((continuous_subtype_val.tendsto _).comp (lim t)) e x
    exact sub_eq_zero.mp (tendsto_nhds_unique (a.sub b) (h e x))

omit [Movers] in
theorem turnOne_continuous (r : Fin n) : Continuous fun z : ℂ => turnOne r z := Continuous.matrix_diagonal (continuous_const.update r continuous_id)

theorem ring_alone (r : Fin n) : RingAlone n r := by
  obtain ⟨H, hH, K, φ, hK, lim, ⟨iso⟩⟩ := the_circle r
  refine ⟨H, fun z => (hH z).trans (turnOne_mem r z).symm, K, φ, hK, lim, ⟨iso.trans circle_is_the_rotations⟩, fun s => ?_⟩
  have c := turnOne_continuous r
  have goesTo : Tendsto (fun j => turnOne r ((s.1 j : Circle) : ℂ)) atTop (𝓝 (turnOne r (φ s : ℂ))) := (c.tendsto _).comp ((continuous_subtype_val.tendsto _).comp (lim s))
  have one : turnOne r (1 : ℂ) = 1 := by simp [turnOne]
  rw [MonoidHom.mem_ker]
  constructor
  · intro h e x
    have := (table_to goesTo e x).sub_const (table 1 e x); rw [h, Circle.coe_one, one, sub_self] at this; exact this
  · intro h
    have : turnOne r (φ s : ℂ) = 1 := table_tells fun e x => sub_eq_zero.mp (tendsto_nhds_unique ((table_to goesTo e x).sub_const (table 1 e x)) (h e x))
    have := congrFun (congrFun this r) r
    exact Circle.ext (by simpa [turnOne] using this)

theorem ring_kept (r : Fin n) (H : Subgroup (unitaryGroup (Fin n) ℂ)) (hH : ∀ V : unitaryGroup (Fin n) ℂ, V ∈ H ↔ (V : Matrix (Fin n) (Fin n) ℂ) ∈ turns n) : RingKept n r H := by
  have : IsTopologicalGroup (unitaryGroup (Fin n) ℂ) :=
    { continuous_mul := (continuous_subtype_val.comp continuous_fst |>.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _ }
  have mul : ∀ V W : unitaryGroup (Fin n) ℂ, Keeps r (V : Matrix (Fin n) (Fin n) ℂ) → Keeps r (W : Matrix (Fin n) (Fin n) ℂ) → Keeps r ((V * W : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rintro V W ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨d * c, by rw [show ((V * W : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * W from rfl, ← mulVec_mulVec, hd, mulVec_smul, hc, smul_smul]⟩
  have inv : ∀ V : unitaryGroup (Fin n) ℂ, Keeps r (V : Matrix (Fin n) (Fin n) ℂ) → Keeps r ((V⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rintro V ⟨c, hc⟩
    refine ⟨star c, ?_⟩
    show (star (V : Matrix (Fin n) (Fin n) ℂ)) *ᵥ _ = _
    rw [star_eq_conjTranspose]
    have n1 := column_of _ (unitary_is V) r c hc
    have hcc : star c * c = 1 := by rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, n1]; simp
    have := congrArg (fun w => star c • ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ w)) hc
    simp only [mulVec_mulVec, unitary_is, one_mulVec, mulVec_smul, smul_smul] at this
    rw [hcc, one_smul] at this; exact this.symm
  let K : Subgroup (ℕ → H) :=
    { carrier := {s | (∀ j, Keeps r ((s j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) ∧ ∃ g, Tendsto (fun j => (s j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 g)}
      mul_mem' := by rintro s t ⟨a, g, hg⟩ ⟨b, h, hh⟩; exact ⟨fun j => mul _ _ (a j) (b j), g * h, hg.mul hh⟩
      one_mem' := ⟨fun j => ⟨1, by rw [one_smul]; exact one_mulVec _⟩, 1, tendsto_const_nhds⟩
      inv_mem' := by rintro s ⟨a, g, hg⟩; exact ⟨fun j => inv _ (a j), g⁻¹, hg.inv⟩ }
  have lim : ∀ s : K, Tendsto (fun j => (s.1 j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 s.2.2.choose) := fun s => s.2.2.choose_spec
  have coe : ∀ {x : ℕ → unitaryGroup (Fin n) ℂ} {g : unitaryGroup (Fin n) ℂ}, Tendsto x atTop (𝓝 g) → Tendsto (fun j => (x j : Matrix (Fin n) (Fin n) ℂ)) atTop (𝓝 (g : Matrix (Fin n) (Fin n) ℂ)) := fun h => (continuous_subtype_val.tendsto _).comp h
  have ent : ∀ {x : ℕ → Matrix (Fin n) (Fin n) ℂ} {g : Matrix (Fin n) (Fin n) ℂ} (a b : Fin n), Tendsto x atTop (𝓝 g) → Tendsto (fun j => x j a b) atTop (𝓝 (g a b)) := fun a b h => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h a) b
  have keeps : ∀ s : K, Keeps r ((s.2.2.choose : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := fun s => by
    refine ⟨(s.2.2.choose : Matrix (Fin n) (Fin n) ℂ) r r, funext fun a => ?_⟩
    by_cases h : a = r
    · subst h; simp
    · have z : ∀ j, ((s.1 j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a r = 0 := fun j => by have := congrFun (keeps_corner (s.2.1 j)) a; simpa [h] using this
      have := ent a r (coe (lim s)); simp only [z] at this
      have := tendsto_nhds_unique this tendsto_const_nhds
      simp [h, this]
  let φ : K →* Circle :=
    { toFun := fun s => ⟨(s.2.2.choose : Matrix (Fin n) (Fin n) ℂ) r r, mem_sphere_zero_iff_norm.mpr (column_of _ (unitary_is _) r _ (keeps_corner (keeps s)))⟩
      map_one' := Circle.ext (by
        have := tendsto_nhds_unique (lim 1) (tendsto_const_nhds (x := (1 : unitaryGroup (Fin n) ℂ)))
        show ((_ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r r = 1; rw [this]; simp)
      map_mul' := fun s t => Circle.ext (by
        have e := tendsto_nhds_unique (lim (s * t)) ((lim s).mul (lim t))
        show ((_ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r r = _ * _
        rw [e]
        have k := keeps_corner (keeps t)
        have := congrFun (congrArg (fun w => ((s.2.2.choose : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ w) k) r
        simp only [mulVec_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
        rw [mul_comm]; simpa using this) }
  have goesTo : ∀ (s : K) (F : Fam n), Tendsto (fun j => ((((s.1 j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ num F) r).re) atTop (𝓝 (((φ s : ℂ) * num F r).re)) := fun s F => by
    have e : ∀ j, (((s.1 j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ num F) r = ((s.1 j : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r r * num F r := fun j => keeps_row (unitary_is _) (keeps_corner (s.2.1 j)) _
    simp only [e]
    exact (continuous_re.tendsto _).comp ((ent r r (coe (lim s))).mul_const _)
  refine ⟨K, φ, fun s => Iff.rfl, fun s => ⟨_, lim s, keeps_corner (keeps s)⟩, ⟨(QuotientGroup.quotientKerEquivOfSurjective φ fun c => ?_).trans circle_is_the_rotations⟩, fun s => ?_⟩
  · have hc : (c : ℂ) ∈ closure {z : ℂ | Turn z (turnOne r z)} := by rw [(the_turn n).circle_one r]; simpa using Circle.norm_coe c
    obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.mp hc
    have un : ∀ z : ℂ, ‖z‖ = 1 → turnOne r z ∈ unitaryGroup (Fin n) ℂ := fun z hz => Unitary.mem_iff.mpr ⟨turnOne_unitary r z hz, mul_eq_one_comm.mp (turnOne_unitary r z hz)⟩
    have cont := turnOne_continuous r
    let g : unitaryGroup (Fin n) ℂ := ⟨turnOne r c, un _ (Circle.norm_coe c)⟩
    let y : ℕ → H := fun j => ⟨⟨turnOne r (x j), un _ (hx j).1⟩, (hH _).mpr ⟨turnOne_unitary r _ (hx j).1, (hx j).2⟩⟩
    have hy : Tendsto (fun j => (y j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 g) := tendsto_subtype_rng.mpr ((cont.tendsto _).comp hl)
    let s : K := ⟨y, fun j => ⟨x j, turnOne_single r _⟩, g, hy⟩
    refine ⟨s, Circle.ext ?_⟩
    show ((s.2.2.choose : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r r = _
    rw [tendsto_nhds_unique (lim s) hy]; simp [g, turnOne]
  · rw [MonoidHom.mem_ker]
    constructor
    · intro h F; have := goesTo s F; rw [h, Circle.coe_one, one_mul, num_re] at this; exact this
    · intro h
      have key : ∀ F : Fam n, ((φ s : ℂ) * num F r).re = (num F r).re := fun F => by rw [tendsto_nhds_unique (goesTo s F) (h F), num_re]; rfl
      have a := key [fun _ => (true, true)]; have b := key [fun _ => (false, true)]
      rw [num_one, vec, val] at a b
      simp at a b
      exact Circle.ext (Complex.ext (by simp; linarith) (by simp; linarith))

/-- two ways round, one page: with the reference turned as well, no score sees it exactly when the two are turned alike -/
theorem reference_turned (hn : 1 ≤ n) (L₀ L : ℕ) (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L) (z₀ z : ℂ) (n₀ : ‖z₀‖ = 1) (n₁ : ‖z‖ = 1) (A B : List ℕ) (hA : (A.map fun a => (I : ℂ) ^ a).sum = L₀ * z₀) (hB : (B.map fun b => (I : ℂ) ^ b).sum = L * z) :
    ((∀ (F : List (Page n)), (∀ P ∈ F, P.book = ∅) → ∀ (E : Fam n) (S : Merged n), scores E S ((bothTurned A B F).map Page.reads) = scores E S ((List.replicate (L₀ * L) (F.map Page.reads)).flatten)) ↔ z = z₀) := by
  have copy : ∀ (j : ℕ) (F : Fam n), num (List.replicate j F).flatten = (j : ℂ) • num F := fun j F => by
    induction j with
    | zero => simp [num]
    | succ j ih => rw [List.replicate_succ, List.flatten_cons, num_append, ih]; push_cast; rw [add_smul, one_smul, add_comm]
  have s0 : star z₀ * z₀ = 1 := by rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, n₀]; simp
  have nz : ((L₀ : ℂ) * L) ≠ 0 := by exact_mod_cast (Nat.mul_pos h₀ h₁).ne'
  have w : star (A.map fun a => (I : ℂ) ^ a).sum * (B.map fun b => (I : ℂ) ^ b).sum = ((L₀ : ℂ) * L) * (star z₀ * z) := by rw [hA, hB, star_mul', star_natCast]; ring
  constructor
  · intro h
    let P : Page n := blank fun _ => (true, true)
    have e : num ((bothTurned A B [P]).map Page.reads) = num (List.replicate (L₀ * L) ([P].map Page.reads)).flatten := tests_tell _ _ fun E => by
      have := congrArg (Int.cast (R := ℝ)) (h [P] (by simp [P, blank]) E [[]])
      rw [scores_eq, scores_eq, mat_single, mat1_nil, one_mulVec, one_mulVec] at this; linarith
    rw [num_both A B [P] (by simp [P, blank]), copy, w] at e
    have := congrFun e ⟨0, by omega⟩
    rw [List.map_cons, List.map_nil, num_one, blank_reads] at this
    simp only [Pi.smul_apply, smul_eq_mul, vec, val, if_true, one_mul] at this
    have := mul_right_cancel₀ one_add_I this
    push_cast at this
    have : star z₀ * z = 1 := mul_left_cancel₀ nz (by rw [this, mul_one])
    calc z = (z₀ * star z₀) * z := by rw [mul_comm z₀, s0, one_mul]
      _ = z₀ := by rw [mul_assoc, this, mul_one]
  · rintro rfl F hF E S
    have e : num ((bothTurned A B F).map Page.reads) = num (List.replicate (L₀ * L) (F.map Page.reads)).flatten := by rw [num_both A B F hF, copy, w, s0, mul_one]; push_cast; rfl
    have : (scores E S ((bothTurned A B F).map Page.reads) : ℝ) = scores E S (List.replicate (L₀ * L) (F.map Page.reads)).flatten := by rw [scores_eq, scores_eq, e]
    exact_mod_cast this

/-- **a loop, or any runs merged, as one run of a page with rings for every member,** there and back -/
theorem one_run (S : Merged n) : ∃ W : Run (S.length * n), ∀ x : Reading n, members S.length (run W (many S.length x)) = after S [x] ∧ members S.length (run (goBack W) (many S.length x)) = after (S.map goBack) [x] := by
  obtain ⟨W, hW⟩ := side_by_side S
  have flat : ∀ S : Merged n, ∀ x, after S [x] = S.map fun u => run u x := fun S x => by
    induction S with
    | nil => rfl
    | cons u S ih => rw [List.map_cons, ← ih]; rfl
  have back : ∀ (z : Reading (S.length * n)) (i : Fin S.length) (r : Fin n), run (goBack W) z (finProdFinEquiv (i, r)) = run (goBack (S.get i)) (fun r => z (finProdFinEquiv (i, r))) r := fun z i r => by
    let y : Reading (S.length * n) := fun a => run (goBack (S.get (finProdFinEquiv.symm a).1)) (fun r => z (finProdFinEquiv ((finProdFinEquiv.symm a).1, r))) (finProdFinEquiv.symm a).2
    have yi : ∀ i, (fun r => y (finProdFinEquiv (i, r))) = run (goBack (S.get i)) fun r => z (finProdFinEquiv (i, r)) := fun i => by funext r; simp only [y, Equiv.symm_apply_apply]
    have wy : run W y = z := funext fun a => by
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective a
      rw [hW, yi, (goBack_does _ _).2]
    rw [← wy, (goBack_does W y).1]
    show y _ = _
    rw [wy]; exact congrFun (yi i) r
  refine ⟨W, fun x => ⟨?_, ?_⟩⟩
  · rw [flat, members]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    funext r; rw [hW]; simp [many]
  · rw [flat, members]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    funext r; rw [back]; simp [many]

theorem clauses3 (n : ℕ) : Clauses3 n := by
  have same := same_iff (n := n)
  have eq := loopTurns_eq (n := n)
  have fk := first_knock (n := n)
  refine
    { loops := loop_iff
      there_and_back := goBack_does
      a_group := ?_
      back_is := fun L S l => ?_
      faithful := fun x hx => ?_
      rate := fun r F => ⟨fk r F, ?_, num_re F r⟩
      two_counts := fun r => ⟨fun F F' => ?_, fun _ => (true, true), fun _ => (true, false), ?_, ?_⟩
      one_alone_is_seen := fun hn r z hz L S l e => ?_
      one_turn := fun L L' S S' hL hL' => ?_
      near_all := ⟨fun r => ⟨near_circle r, ?_⟩, ?_, never_home⟩
      of_one_piece := by rw [eq]; exact of_one_piece n
      carried_over := fun r s L S l c hc z => ?_
      common_goes_with_all := ⟨fun z L Z hZ hL S => ?_, (the_turn n).goes_with_all⟩
      the_knock := ⟨mat1_knock, fun u => ?_, ?_, ?_, fun u => ?_, (the_knock_in_sums n).1, (the_knock_in_sums n).2.1, (the_knock_in_sums n).2.2.1, (the_knock_in_sums n).2.2.2⟩
      generated := ?_
      common_turn := fun hn z L S l e => ⟨fun N hN F hF Q => ?_, fun hz => ?_⟩
      a_table := fun L S e x => ?_
      settled := ⟨?_, ring_alone⟩
      how_fine := ⟨fun u hu N hN => ?_, fun r L S l z hz => no_finer_loop r L S l z hz⟩
      rate_along_loops := fun r => ⟨fun j => ?_, fun F => ?_, ?_⟩
      one_run := fun L S _ => ?_
      reference_turned := reference_turned }
  · obtain ⟨H, hH⟩ := a_group n
    refine ⟨H, fun V => by rw [eq]; exact hH V, fun V hV => ?_⟩
    rw [eq] at hV
    exact ⟨⟨V, Unitary.mem_iff.mpr ⟨hV.1, mul_eq_one_comm.mp hV.1⟩⟩, rfl⟩
  · have u := loop_unitary l
    have adj : turnOf L (S.map goBack) = (turnOf L S)ᴴ := by rw [turnOf, turnOf, mat_backs, conjTranspose_smul, star_inv₀, star_natCast]
    refine ⟨adj, by rw [adj, u], by rw [adj]; exact mul_eq_one_comm.mp u, fun x y => ?_, fun x y => ?_⟩
    · rw [form, form, one_mulVec, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, u, one_mulVec]
    · rw [form, form, one_mulVec, one_mulVec, adj, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  · rw [form, one_mulVec]
    have : 0 < (star x ⬝ᵥ x).re := lt_of_le_of_ne (by rw [size_nonneg]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg _) fun h0 => hx ((size_zero _).mp h0.symm)
    linarith
  · rw [fk]
    have d1 : HasDerivAt (fun t : ℝ => exp (t * I) * num F r) (I * num F r) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp.mul_const (num F r)
      simpa using this
    exact reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) d1
  · rw [show (first r F = first r F' ∧ first r (after [knock n] F) = first r (after [knock n] F')) ↔ ((num F r).re = (num F' r).re ∧ (I * num F r).re = (I * num F' r).re) by
      rw [← fk, ← fk, num_re, num_re]; exact and_congr (by simp [first]) (by simp)]
    refine ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun e => Complex.ext e.1 ?_⟩
    have := e.2; simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_inj] at this; exact this
  · simp [first, count, side]
  · intro e
    have := congrArg (Int.cast (R := ℝ)) e
    rw [fk, fk] at this; simp [num, vec, val] at this; norm_num at this
  · -- one ring turned alone is seen
    by_contra hall; push Not at hall
    have nz : ‖z‖ = 1 := by
      have := loop_unitary l; rw [e] at this; exact column_of _ this r z (turnOne_single r z)
    obtain ⟨a, ha⟩ : ∃ a : Fin n, a ≠ r := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      exact exists_ne r
    have ne : (L : ℂ) ≠ 0 := by have := l.1; exact_mod_cast (by omega : L ≠ 0)
    have hS : mat S = (L : ℂ) • turnOne r z := by rw [← e, turnOf, smul_smul, mul_inv_cancel₀ ne, one_smul]
    have n0 : num [(full : Reading n)] ≠ 0 := fun h0 => by have := congrFun h0 r; rw [num_one] at this; exact one_add_I (by simpa [vec, full, val] using this)
    have n1 : num (after S [full]) ≠ 0 := fun h0 => by
      have := congrFun h0 a
      rw [num_after, hS, smul_mulVec, Pi.smul_apply, turnOne, mulVec_diagonal, num_one, Function.update_of_ne ha] at this
      simp only [smul_eq_mul, Pi.one_apply, one_mul, Pi.zero_apply, mul_eq_zero] at this
      exact this.elim ne fun t => one_add_I (by simpa [vec, full, val] using t)
    have agree : Set.EqOn (stateMap (after S [full])) (stateMap [full]) (Set.range fun u : Run n => effect 1 [u]) := by
      rintro _ ⟨u, rfl⟩
      have := hall [full] u; rw [oneShare_eq 1 le_rfl _ n1, oneShare_eq 1 le_rfl _ n0] at this; exact this
    let A : Matrix (Fin n) (Fin n) ℂ := single a r 1 + single r a 1
    have hA := LinearMap.eqOn_span agree ((clauses2 n).effects_span A (by simp [A, add_comm, conjTranspose_single]))
    have sz : (star (num (after S [full])) ⬝ᵥ num (after S [full])).re = (L * L : ℝ) * (star (num [(full : Reading n)]) ⬝ᵥ num [(full : Reading n)]).re := by
      rw [num_after, hS, smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, turnOne_unitary r z nz, one_mulVec, star_natCast, smul_eq_mul,
        show ((L : ℂ) * L) = ((L * L : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    have read : ∀ v : Fin n → ℂ, (star v ⬝ᵥ A *ᵥ v).re = 2 * (star (v a) * v r).re := fun v => by
      have : star v ⬝ᵥ A *ᵥ v = star (v a) * v r + star (v r) * v a := by
        simp only [A, add_mulVec, dotProduct_add, single_mulVec, dotProduct_single, Pi.star_apply, one_mul]
        simp [dotProduct, Function.update_apply, Pi.single_apply]
      rw [this, add_re]; simp; ring
    have L0 : (0 : ℝ) < L := by have := l.1; exact_mod_cast this
    have s0 := size_pos n0
    have va : num (after S [full]) a = L * (1 + I) := by rw [num_after, hS, smul_mulVec, Pi.smul_apply, turnOne, mulVec_diagonal, num_one, Function.update_of_ne ha]; simp [vec, full, val]
    have vr : num (after S [full]) r = L * (z * (1 + I)) := by rw [num_after, hS, smul_mulVec, Pi.smul_apply, turnOne, mulVec_diagonal, num_one, Function.update_self]; simp [vec, full, val]
    have fin : (star (num (after S [full])) ⬝ᵥ A *ᵥ num (after S [full])).re / ((L * L : ℝ) * (star (num [(full : Reading n)]) ⬝ᵥ num [(full : Reading n)]).re) =
        (star (num [(full : Reading n)]) ⬝ᵥ A *ᵥ num [(full : Reading n)]).re / (star (num [(full : Reading n)]) ⬝ᵥ num [(full : Reading n)]).re := by rw [← sz]; exact hA
    have two : star (1 + I : ℂ) * (1 + I) = ((2 : ℝ) : ℂ) := by rw [star_two]; simp
    rw [num_one] at s0
    rw [read, read, va, vr, num_one, show vec (full : Reading n) a = 1 + I by simp [vec, full, val], show vec (full : Reading n) r = 1 + I by simp [vec, full, val], two, ofReal_re,
      show star ((L : ℂ) * (1 + I)) * (L * (z * (1 + I))) = ((L * L * 2 : ℝ) : ℂ) * z by rw [star_mul', star_natCast]; push_cast; push_cast at two; linear_combination (L : ℂ) * L * z * two, re_ofReal_mul,
      div_eq_div_iff (by positivity) s0.ne'] at fin
    have rz : z.re = 1 := by
      have p : (0 : ℝ) < L * L * (star (vec (full : Reading n)) ⬝ᵥ vec (full : Reading n)).re := by positivity
      have : (L * L * (star (vec (full : Reading n)) ⬝ᵥ vec (full : Reading n)).re : ℝ) * (z.re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with t | t
      · exact absurd t p.ne'
      · linarith
    have s : z.re ^ 2 + z.im ^ 2 = 1 := by have := normSq_eq_norm_sq z; rw [nz, normSq_apply] at this; nlinarith
    exact hz (Complex.ext rz (by rw [rz] at s; have : z.im ^ 2 = 0 := by linarith
                                 simpa using this))
  · have ne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have ne' : (L' : ℂ) ≠ 0 := by exact_mod_cast (by omega : L' ≠ 0)
    rw [same, mat_copies, mat_copies, turnOf, turnOf]
    constructor
    · intro e
      have := congrArg (fun M => ((L : ℂ) * L') • M) e
      simp only [smul_smul] at this
      rw [show (L : ℂ) * L' * (L : ℂ)⁻¹ = L' by field_simp, show (L : ℂ) * L' * (L' : ℂ)⁻¹ = L by field_simp] at this; exact this
    · intro e
      have := congrArg (fun M => ((L : ℂ) * L')⁻¹ • M) e
      simp only [smul_smul] at this
      rw [show ((L : ℂ) * L')⁻¹ * L' = (L : ℂ)⁻¹ by field_simp, show ((L : ℂ) * L')⁻¹ * L = (L' : ℂ)⁻¹ by field_simp] at this; exact this
  · rw [← (the_turn n).circle_one r]; congr 1; ext z; exact turnOne_mem r z
  · rw [eq]; exact whole_unitary n
  · have u := loop_unitary l
    rw [show turnOf L (S.map goBack) = (turnOf L S)ᴴ by rw [turnOf, turnOf, mat_backs, conjTranspose_smul, star_inv₀, star_natCast]]
    exact carried_over _ u r s c hc z
  · have ne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have : mat Z = ((L : ℂ) * z) • 1 := by rw [mul_smul, ← hZ, turnOf, smul_smul, mul_inv_cancel₀ ne, one_smul]
    rw [same, mat_andThen, mat_andThen, this]; simp
  · rw [same, mat_single, mat_single, mat1_append, mat1_append, mat1_knock]; simp
  · rw [same, mat_cons, mat_single, mat1_append, mat1_knock, mat1_nil, smul_mul_smul_comm, I_mul_I]; simp [mat]
  · rw [same, mat_cons, mat_single, goBack_is, mat1_knock, conjTranspose_smul]; simp [mat]
  · rw [mat1_append, mat1_knock]; simp
  · rw [eq_top_iff]; rintro A -
    obtain ⟨c, rfl⟩ := (runs n).every_matrix A
    exact Subalgebra.sum_mem _ fun u _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self u)) _
  · -- a common turn changes no share
    have ne : (L : ℂ) ≠ 0 := by have := l.1; exact_mod_cast (by omega : L ≠ 0)
    have hS : mat S = ((L : ℂ) * z) • 1 := by rw [mul_smul, ← e, turnOf, smul_smul, mul_inv_cancel₀ ne, one_smul]
    have z0 : (L : ℂ) * z ≠ 0 := by
      intro z0
      have l1 := l.1
      have := congrFun (congrFun ((loop_iff L S).mp l).2 ⟨0, by omega⟩) ⟨0, by omega⟩
      rw [hS, z0] at this; simp at this; omega
    have nn : num (after S F) = ((L : ℂ) * z) • num F := by rw [num_after, hS, smul_mulVec, one_mulVec]
    have p : 0 < normSq ((L : ℂ) * z) := normSq_pos.mpr z0
    rw [oneShare_eq N hN _ (by rw [nn]; exact smul_ne_zero z0 hF), oneShare_eq N hN F hF, stateOf, stateOf, nn, star_smul, mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_smul, smul_smul, show star ((L : ℂ) * z) * (L * z) = ((normSq ((L : ℂ) * z) : ℝ) : ℂ) by rw [mul_comm, star_def, mul_conj], smul_eq_mul, smul_eq_mul, re_ofReal_mul, re_ofReal_mul,
      mul_div_mul_left _ _ p.ne']
  · by_contra hall; push Not at hall
    have ne : (L : ℂ) ≠ 0 := by have := l.1; exact_mod_cast (by omega : L ≠ 0)
    have := (same _ _).mp (((clauses2 n).same_singly S (List.replicate L [])).mpr hall)
    rw [mat_nothings] at this
    have t : turnOf L S = 1 := by rw [turnOf, this, smul_smul, inv_mul_cancel₀ ne, one_smul]
    rw [e] at t
    have := congrFun (congrFun t ⟨0, by omega⟩) ⟨0, by omega⟩
    exact hz (by simpa using this)
  · rw [scores_form, num_one, num_one, form, form, turnOf, smul_mulVec, dotProduct_smul, smul_eq_mul, ← ofReal_natCast, ← ofReal_inv, re_ofReal_mul]; ring
  · obtain ⟨H, hH⟩ := a_group n
    exact ⟨H, fun V => by rw [eq]; exact hH V, all_settled H hH, fun r => ring_kept r H hH⟩
  · obtain ⟨L, z, hL, hL', hz, near, ⟨S, l, e, all⟩, -⟩ := as_fine (n := n) u hu N hN
    have ne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨L, S, z, (loop_iff L S).mpr ⟨hL, ?_⟩, by rw [turnOf, e, smul_smul, inv_mul_cancel₀ ne, one_smul], near.trans (by gcongr; norm_num), l, hL', all⟩
    rw [e, conjTranspose_smul, smul_mul_smul_comm, conjTranspose_smul, smul_mul_smul_comm, conjTranspose_one, Matrix.one_mul, star_natCast, star_def, mul_comm (starRingEnd ℂ z), mul_conj, normSq_eq_norm_sq, hz]
    simp
  · refine ⟨_, ?_, rfl⟩
    rw [eq]
    have p : (0 : ℝ) < (j : ℝ) ^ 2 + 1 := by positivity
    have p' : ((j : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast p.ne'
    refine whole_turn _ ?_ (j ^ 2 + 1) (by omega) (diagonal fun _ => (⟨j, 1⟩ : GaussianInt) ^ 2) ?_
    · rw [conjTranspose_smul, smul_mul_smul_comm, conjTranspose_one, Matrix.one_mul]
      have : star (((j : ℂ) + I) ^ 2 / ((j : ℂ) ^ 2 + 1)) * (((j : ℂ) + I) ^ 2 / ((j : ℂ) ^ 2 + 1)) = 1 := by
        rw [star_div₀, star_pow, star_add, star_add, star_pow, star_natCast, star_one, star_def, conj_I, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero p' p')]
        linear_combination (-(2 * (j : ℂ) ^ 2 + 1 - I ^ 2)) * I_sq
      rw [this, one_smul]
    · rw [diagonal_map (by simp)]
      ext a c; rw [diagonal_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply]
      split
      · simp only [map_pow, GaussianInt.toComplex_def, smul_eq_mul, mul_one]; push_cast; field_simp
      · simp
  · -- the rate, along those turns
    rw [fk]
    have e : ∀ j : ℕ, (j : ℝ) / 2 * ((((j : ℂ) + I) ^ 2 / ((j : ℂ) ^ 2 + 1) * num F r).re - first r F) = (((j : ℂ) * (j + I) / ((j : ℂ) ^ 2 + 1)) * (I * num F r)).re := fun j => by
      have p : (0 : ℝ) < (j : ℝ) ^ 2 + 1 := by positivity
      have p' : ((j : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast p.ne'
      rw [show (first r F : ℝ) = (num F r).re from (num_re F r).symm, ← sub_re, show (j : ℝ) / 2 = ((j / 2 : ℝ)) by rfl, ← re_ofReal_mul]
      congr 1; push_cast; field_simp; linear_combination (-(num F r) * (j : ℂ)) * I_sq
    simp only [e]
    have lim : Tendsto (fun j : ℕ => ((j : ℂ) * (j + I) / ((j : ℂ) ^ 2 + 1))) atTop (𝓝 1) := by
      have t : Tendsto (fun j : ℕ => ((j : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)
      have a : Tendsto (fun j : ℕ => (1 + ((j : ℂ))⁻¹ * I) / (1 + ((j : ℂ))⁻¹ ^ 2)) atTop (𝓝 ((1 + 0 * I) / (1 + 0 ^ 2))) :=
        (tendsto_const_nhds.add (t.mul_const I)).div (tendsto_const_nhds.add (t.pow 2)) (by simp)
      rw [show ((1 + 0 * I) / (1 + 0 ^ 2) : ℂ) = 1 by simp] at a
      refine a.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j hj
      have j0 : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
      have p' : ((j : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (j : ℝ) ^ 2 + 1).ne'
      field_simp
    have := (continuous_re.tendsto _).comp (lim.mul_const (I * num F r))
    rwa [one_mul] at this
  · refine ⟨[fun _ => (true, true), fun _ => (false, true)], [fun _ => (true, false), fun _ => (false, false)], by simp [first, count, side], by simp [first, count, side], ?_, ?_⟩
    · have := fk r [fun _ => (true, true), fun _ => (false, true)]
      have : (first r (after [knock n] [fun _ => (true, true), fun _ => (false, true)]) : ℝ) = -2 := by rw [this]; simp [num, vec, val]; norm_num
      exact_mod_cast this
    · have := fk r [fun _ => (true, false), fun _ => (false, false)]
      have : (first r (after [knock n] [fun _ => (true, false), fun _ => (false, false)]) : ℝ) = 2 := by rw [this]; simp [num, vec, val]; norm_num
      exact_mod_cast this
  · obtain ⟨W, hW⟩ := one_run S
    exact ⟨W, fun x => ⟨(hW x).1, (hW x).2, fun P hP _ V _ => ⟨goes_holds _ P hP, linesFor_do V P hP⟩⟩⟩

end Minimal.Stages
#print axioms Minimal.Stages.clauses3
