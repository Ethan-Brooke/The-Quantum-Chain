/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalStages

/-!
**Why two members need a ring for each pair.**

A member of `m` rings is *held* on a page of `N` rings when each of its runs is some run of the page, one after another goes to one after another, two merged runs that are scored alike by themselves are scored alike there,
and to turn every ring of the member once is to turn the page once. Let two members be held on one page, and let their runs go in either order. Then the page is a ring for each pair, some whole number of times over, and each
member's runs act on its own part of the pair.
-/

set_option autoImplicit false

open Matrix Complex
open scoped Kronecker

namespace Minimal.Stages

variable [Movers] {m n N : ℕ}

/-- **a member held on a page** -/
structure Held (m N : ℕ) where
  go : Run m → Run N
  /-- to do nothing is nothing there, and one after another is one after another -/
  still : ∀ x, run (go []) x = x
  in_turn : ∀ u v x, run (go (u ++ v)) x = run (go v) (run (go u) x)
  /-- merged runs that are scored alike by themselves are scored alike there -/
  as_alone : ∀ S S' : Merged m, (∀ E P, scores E S P = scores E S' P) → ∀ E P, scores E (S.map go) P = scores E (S'.map go) P
  /-- to turn every ring of the member once is to turn the page once -/
  one_turn : ∀ x, run (go (knock m)) x = fun r => Simple.turn (x r)

/-- two members' runs go in either order -/
def EitherOrder (A : Held m N) (B : Held n N) : Prop := ∀ u v x, run (B.go v) (run (A.go u) x) = run (A.go u) (run (B.go v) x)

theorem mat1_of_run {u v : Run N} (h : ∀ x, run u x = run v x) : mat1 u = mat1 v := mat_ext_vec _ _ fun x => by rw [← vec_run, ← vec_run, h]

/-- the matrix of whole numbers that a run has -/
noncomputable def whole (u : Run m) : Matrix (Fin m) (Fin m) GaussianInt := (mat_whole [u]).choose
theorem whole_is (u : Run m) : (whole u).map GaussianInt.toComplex = mat1 u := by rw [← mat_single]; exact (mat_whole [u]).choose_spec

namespace Held

variable (A : Held m N)

theorem mat_go {S S' : Merged m} (h : mat S = mat S') : mat (S.map A.go) = mat (S'.map A.go) := ((runs N).told _ _).1 (A.as_alone S S' (((runs m).told S S').2 h))
theorem go_nil : mat1 (A.go []) = 1 := by rw [← mat1_nil (n := N)]; exact mat1_of_run fun x => A.still x
theorem go_append (u v : Run m) : mat1 (A.go (u ++ v)) = mat1 (A.go v) * mat1 (A.go u) := by rw [← mat1_append]; exact mat1_of_run fun x => by rw [A.in_turn, run_append]
theorem mat_cons (u : Run N) (S : Merged N) : mat (u :: S) = mat1 u + mat S := by simp [mat]
theorem go_then (S V : Merged m) : mat ((andThen S V).map A.go) = mat (V.map A.go) * mat (S.map A.go) := by
  have one : ∀ u, mat ((V.map (u ++ ·)).map A.go) = mat (V.map A.go) * mat1 (A.go u) := fun u => by
    induction V with
    | nil => simp [mat]
    | cons v V ih => simp only [List.map_cons] at ih ⊢; rw [mat_cons, mat_cons, ih, A.go_append, Matrix.add_mul]
  induction S with
  | nil => simp [mat, andThen]
  | cons u S ih => rw [show andThen (u :: S) V = V.map (u ++ ·) ++ andThen S V from rfl, List.map_append, mat_append, one, ih, List.map_cons, mat_cons, Matrix.mul_add]
theorem go_knock (u : Run m) : mat1 (A.go (u ++ knock m)) = I • mat1 (A.go u) := by
  rw [go_append, show mat1 (A.go (knock m)) = I • 1 from by rw [← mat1_knock (n := N)]; exact mat1_of_run fun x => by rw [A.one_turn, knocked], Matrix.smul_mul, Matrix.one_mul]

/-- runs merged with the matrix `2 G` -/
noncomputable def pick (G : Matrix (Fin m) (Fin m) GaussianInt) : Merged m := (every_doubled G).choose
theorem pick_is (G : Matrix (Fin m) (Fin m) GaussianInt) : mat (pick G) = (2 : ℂ) • G.map GaussianInt.toComplex := (every_doubled G).choose_spec

/-- what the member's matrices are there -/
noncomputable def there : Matrix (Fin m) (Fin m) GaussianInt →+ Matrix (Fin N) (Fin N) ℂ :=
  AddMonoidHom.mk' (fun G => (1 / 2 : ℂ) • mat ((pick G).map A.go)) fun G G' => by
    rw [← smul_add, ← mat_append, ← List.map_append]
    congr 1; refine A.mat_go ?_
    rw [mat_append, pick_is, pick_is, pick_is, ← smul_add]; congr 1; ext i j; simp

theorem there_is {S : Merged m} {G : Matrix (Fin m) (Fin m) GaussianInt} (h : mat S = (2 : ℂ) • G.map GaussianInt.toComplex) : A.there G = (1 / 2 : ℂ) • mat (S.map A.go) := by
  show (1 / 2 : ℂ) • mat ((pick G).map A.go) = _
  rw [A.mat_go ((pick_is G).trans h.symm)]

theorem there_run (u : Run m) : A.there (whole u) = mat1 (A.go u) := by
  rw [A.there_is (S := [u, u]) (by rw [whole_is]; simp [mat, two_smul]), show mat ([u, u].map A.go) = (2 : ℂ) • mat1 (A.go u) by simp [mat, two_smul], smul_smul]; norm_num

theorem there_one : A.there 1 = 1 := by
  rw [A.there_is (S := [[], []]) (by simp [mat, mat1_nil, two_smul]), show mat ([[], []].map A.go) = (2 : ℂ) • mat1 (A.go []) by simp [mat, two_smul], A.go_nil, smul_smul]; norm_num

theorem there_mul (G G' : Matrix (Fin m) (Fin m) GaussianInt) : A.there (G * G') = A.there G * A.there G' := by
  have h : mat (andThen (pick G') (pick G)) = mat (pick (G * G') ++ pick (G * G')) := by
    rw [mat_andThen, mat_append, pick_is, pick_is, pick_is, Matrix.smul_mul, Matrix.mul_smul, ← two_smul ℂ ((2 : ℂ) • _), show (G * G').map GaussianInt.toComplex = G.map GaussianInt.toComplex * G'.map GaussianInt.toComplex from Matrix.map_mul]
  have q := A.mat_go h
  rw [go_then, List.map_append, mat_append] at q
  rw [A.there_is (pick_is G), A.there_is (pick_is G'), A.there_is (pick_is (G * G')), Matrix.smul_mul, Matrix.mul_smul, q, ← two_smul ℂ (mat _), smul_smul, smul_smul]; norm_num

theorem there_I (G : Matrix (Fin m) (Fin m) GaussianInt) : A.there ((⟨0, 1⟩ : GaussianInt) • G) = I • A.there G := by
  have e : ∀ S : Merged m, mat (S.map (· ++ knock m)) = I • mat S := fun S => by
    induction S with
    | nil => simp [mat]
    | cons u S ih => rw [List.map_cons, show ∀ (u : Run m) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], show ∀ (u : Run m) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], ih, mat1_append, mat1_knock, smul_add, Matrix.smul_mul, Matrix.one_mul]
  have f : ∀ S : Merged m, mat ((S.map (· ++ knock m)).map A.go) = I • mat (S.map A.go) := fun S => by
    induction S with
    | nil => simp [mat]
    | cons u S ih =>
      simp only [List.map_cons] at ih ⊢
      rw [show ∀ (u : Run N) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], show ∀ (u : Run N) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], ih, A.go_knock, smul_add]
  rw [A.there_is (S := (pick G).map (· ++ knock m)) ?_, f, A.there_is (pick_is G), smul_comm]
  rw [e, pick_is, smul_comm]; congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]; simp [GaussianInt.toComplex_def]

theorem there_star (G : Matrix (Fin m) (Fin m) GaussianInt) : A.there Gᴴ = (A.there G)ᴴ := by
  have one : ∀ u v : Run m, mat1 v = (mat1 u)ᴴ → mat1 (A.go v) = (mat1 (A.go u))ᴴ := fun u v h => by
    have q : mat1 (A.go v) * mat1 (A.go u) = 1 := by
      rw [← A.go_append, ← A.go_nil]
      have := A.mat_go (S := [u ++ v]) (S' := [[]]) (by rw [mat_single, mat_single, mat1_append, h, mat1_unitary, mat1_nil])
      simpa [mat] using this
    calc mat1 (A.go v) = mat1 (A.go v) * (mat1 (A.go u) * (mat1 (A.go u))ᴴ) := by rw [mul_eq_one_comm.1 (mat1_unitary _), Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, q, Matrix.one_mul]
  have all : ∀ S : Merged m, ∃ S', mat S' = (mat S)ᴴ ∧ mat (S'.map A.go) = (mat (S.map A.go))ᴴ := fun S => by
    induction S with
    | nil => exact ⟨[], by simp [mat], by simp [mat]⟩
    | cons u S ih =>
      obtain ⟨S', h, h'⟩ := ih; obtain ⟨v, -, hv⟩ := (runs m).back u
      refine ⟨v :: S', ?_, ?_⟩
      · rw [show ∀ (u : Run m) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], show ∀ (u : Run m) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], h, hv, conjTranspose_add]
      · rw [List.map_cons, List.map_cons, show ∀ (u : Run N) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], show ∀ (u : Run N) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], h', one u v hv, conjTranspose_add]
  obtain ⟨S', h, h'⟩ := all (pick G)
  rw [A.there_is (S := S') ?_, h', A.there_is (pick_is G), conjTranspose_smul]
  · congr 1; simp
  · rw [h, pick_is, conjTranspose_smul]; congr 1
    · simp
    · ext i j; simp [GaussianInt.toComplex_star]

/-- multiples by whole Gaussian numbers -/
theorem there_smul (z : GaussianInt) (G : Matrix (Fin m) (Fin m) GaussianInt) : A.there (z • G) = (z : ℂ) • A.there G := by
  have e : z • G = z.re • G + z.im • ((⟨0, 1⟩ : GaussianInt) • G) := by
    ext i j : 1
    change z * G i j = z.re • G i j + z.im • ((⟨0, 1⟩ : GaussianInt) * G i j)
    apply Zsqrtd.ext <;> simp <;> ring
  rw [e, map_add, map_zsmul, map_zsmul, there_I, GaussianInt.toComplex_def, add_smul, mul_smul, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ]

/-- the units of the member -/
noncomputable def e (i j : Fin m) : Matrix (Fin N) (Fin N) ℂ := A.there (single i j 1)

theorem e_mul (i j k l : Fin m) : A.e i j * A.e k l = if j = k then A.e i l else 0 := by
  rw [e, e, ← there_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]; rfl
  · rw [single_mul_single_of_ne (h := h), map_zero]
theorem e_star (i j : Fin m) : (A.e i j)ᴴ = A.e j i := by rw [e, ← there_star, conjTranspose_single]; simp [e]
theorem e_sum : ∑ i, A.e i i = 1 := by
  simp only [e]
  rw [← map_sum, ← A.there_one]; congr 1
  ext i j : 1; rw [Matrix.sum_apply, one_apply, Finset.sum_eq_single i (fun b _ q => by simp [single_apply, q]) (by simp)]; simp [single_apply]
/-- **a run of the member there, by its own matrix** -/
theorem run_is (u : Run m) : mat1 (A.go u) = ∑ i, ∑ j, mat1 u i j • A.e i j := by
  rw [← there_run]
  conv_lhs => rw [matrix_eq_sum_single (whole u)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (whole u i j) = whole u i j • single i j (1 : GaussianInt) by rw [smul_single]; simp, there_smul, ← whole_is]; rfl

end Held

/-! ## The two together -/

/-- a matrix that is its own square and its own adjoint is made of some columns of length one, each square to the others -/
theorem columns (P : Matrix (Fin N) (Fin N) ℂ) (h : Pᴴ = P) (h2 : P * P = P) : ∃ (k : ℕ) (B : Matrix (Fin N) (Fin k) ℂ), Bᴴ * B = 1 ∧ B * Bᴴ = P := by
  have hP : P.IsHermitian := h
  set U : Matrix (Fin N) (Fin N) ℂ := (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hU
  set d : Fin N → ℂ := fun i => (hP.eigenvalues i : ℂ) with hd
  have u1 : Uᴴ * U = 1 := by have := Unitary.coe_star_mul_self hP.eigenvectorUnitary; exact this
  have sp : P = U * diagonal d * Uᴴ := hP.spectral_theorem
  have dd : diagonal d * diagonal d = diagonal d := by
    have e : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, Uᴴ * (U * X * Uᴴ * (U * Y * Uᴴ)) * U = X * Y := fun X Y => by
      calc Uᴴ * (U * X * Uᴴ * (U * Y * Uᴴ)) * U = (Uᴴ * U) * X * (Uᴴ * U) * Y * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = X * Y := by rw [u1]; simp
    have e1 : Uᴴ * (U * diagonal d * Uᴴ) * U = diagonal d := by
      calc Uᴴ * (U * diagonal d * Uᴴ) * U = (Uᴴ * U) * diagonal d * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [u1]; simp
    rw [← e, ← sp, h2, sp, e1]
  have one : ∀ i, d i ≠ 0 → d i = 1 := fun i q => by
    have := congrFun (congrFun dd i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this
    exact mul_left_cancel₀ q (this.trans (mul_one _).symm)
  classical
  let s := {i : Fin N // d i ≠ 0}
  let E := Fintype.equivFin s
  refine ⟨Fintype.card s, of fun a l => U a (E.symm l).1, ?_, ?_⟩
  · ext a b
    have := congrFun (congrFun u1 (E.symm a).1) (E.symm b).1
    rw [Matrix.mul_apply] at this ⊢
    refine this.trans ?_
    rw [one_apply, one_apply]
    simp only [Subtype.val_injective.eq_iff, E.symm.injective.eq_iff]
  · ext a b
    rw [sp, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp E]
    simp only [mul_diagonal, Equiv.symm_apply_apply, conjTranspose_apply, of_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => d i ≠ 0) (by simp) fun i => U a i * star (U b i), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with q
    · rw [one i q, mul_one]
    · rw [not_not.1 q]; ring

theorem free_units (A : Held m N) (B : Held n N) (free : EitherOrder A B) (i j : Fin m) (k l : Fin n) : A.e i j * B.e k l = B.e k l * A.e i j := by
  have runs' : ∀ u v, mat1 (A.go u) * mat1 (B.go v) = mat1 (B.go v) * mat1 (A.go u) := fun u v => by
    rw [← mat1_append, ← mat1_append]; exact mat1_of_run fun x => by rw [run_append, run_append, free]
  have all : ∀ (S : Merged m) (V : Merged n), mat (S.map A.go) * mat (V.map B.go) = mat (V.map B.go) * mat (S.map A.go) := fun S V => by
    have one : ∀ u, mat1 (A.go u) * mat (V.map B.go) = mat (V.map B.go) * mat1 (A.go u) := fun u => by
      induction V with
      | nil => simp [mat]
      | cons v V ih => rw [List.map_cons, Held.mat_cons, Matrix.mul_add, Matrix.add_mul, ih, runs']
    induction S with
    | nil => simp [mat]
    | cons u S ih => rw [List.map_cons, Held.mat_cons, Matrix.mul_add, Matrix.add_mul, ih, one]
  rw [Held.e, Held.e, A.there_is (Held.pick_is _), B.there_is (Held.pick_is _), Matrix.smul_mul, Matrix.mul_smul, all, Matrix.smul_mul, Matrix.mul_smul]

/-- **The theorem.** Two members held on one page, whose runs go in either order. Then the page has `m n k` rings for some whole number `k`, and by one unitary change of basis each member's runs act on their own part of a pair, and on nothing else -/
theorem pairs_are_forced (A : Held m N) (B : Held n N) (free : EitherOrder A B) (hm : 0 < m) (hn : 0 < n) :
    ∃ (k : ℕ) (W : Matrix (Fin N) (Fin m × Fin n × Fin k) ℂ), N = m * n * k ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ u : Run m, mat1 (A.go u) = W * (mat1 u ⊗ₖ (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)) * Wᴴ) ∧
      ∀ v : Run n, mat1 (B.go v) = W * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (mat1 v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) * Wᴴ := by
  have c := free_units A B free
  let i0 : Fin m := ⟨0, hm⟩; let j0 : Fin n := ⟨0, hn⟩
  set P := A.e i0 i0 * B.e j0 j0 with hP
  obtain ⟨k, C, c1, c2⟩ := columns P (by rw [hP, conjTranspose_mul, A.e_star, B.e_star, c]) (by
    calc P * P = A.e i0 i0 * (B.e j0 j0 * A.e i0 i0) * B.e j0 j0 := by simp only [hP, Matrix.mul_assoc]
      _ = (A.e i0 i0 * A.e i0 i0) * (B.e j0 j0 * B.e j0 j0) := by rw [← c]; simp only [Matrix.mul_assoc]
      _ = P := by rw [A.e_mul, B.e_mul, if_pos rfl, if_pos rfl])
  let W : Matrix (Fin N) (Fin m × Fin n × Fin k) ℂ := of fun r q => (A.e q.1 i0 * B.e q.2.1 j0 * C) r q.2.2
  have PC : P * C = C := by rw [← c2, Matrix.mul_assoc, c1, Matrix.mul_one]
  have w1 : Wᴴ * W = 1 := by
    ext ⟨i, j, l⟩ ⟨i', j', l'⟩
    have e1 : (Wᴴ * W) (i, j, l) (i', j', l') = ((A.e i i0 * B.e j j0 * C)ᴴ * (A.e i' i0 * B.e j' j0 * C)) l l' := rfl
    have e2 : (A.e i i0 * B.e j j0 * C)ᴴ * (A.e i' i0 * B.e j' j0 * C) = if i = i' ∧ j = j' then 1 else 0 := by
      calc _ = Cᴴ * (B.e j0 j * (A.e i0 i * A.e i' i0) * B.e j' j0) * C := by rw [conjTranspose_mul, conjTranspose_mul, A.e_star, B.e_star]; simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [A.e_mul]
          by_cases h : i = i'
          · rw [if_pos h, ← c, Matrix.mul_assoc (A.e i0 i0), B.e_mul]
            by_cases h' : j = j'
            · rw [if_pos h', if_pos ⟨h, h'⟩, Matrix.mul_assoc, ← hP, PC, c1]
            · rw [if_neg h', if_neg fun q => h' q.2]; simp
          · rw [if_neg h, if_neg fun q => h q.1]; simp
    rw [e1, e2, one_apply]
    by_cases h : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h; simp [one_apply]
    · rw [if_neg h, if_neg fun q => h ⟨congrArg Prod.fst q, congrArg (fun x => x.2.1) q⟩]; rfl
  have w2 : W * Wᴴ = 1 := by
    have e1 : W * Wᴴ = ∑ i, ∑ j, (A.e i i0 * B.e j j0 * C) * (A.e i i0 * B.e j j0 * C)ᴴ := by
      ext r s
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Matrix.sum_apply]
      rfl
    rw [e1]
    have e2 : ∀ i j, (A.e i i0 * B.e j j0 * C) * (A.e i i0 * B.e j j0 * C)ᴴ = A.e i i * B.e j j := fun i j => by
      calc _ = A.e i i0 * B.e j j0 * (C * Cᴴ) * (B.e j0 j * A.e i0 i) := by rw [conjTranspose_mul, conjTranspose_mul, A.e_star, B.e_star]; simp only [Matrix.mul_assoc]
        _ = A.e i i0 * (B.e j j0 * A.e i0 i0) * (B.e j0 j0 * B.e j0 j) * A.e i0 i := by rw [c2, hP]; simp only [Matrix.mul_assoc]
        _ = A.e i i0 * A.e i0 i0 * (B.e j j0 * B.e j0 j) * A.e i0 i := by rw [← c, B.e_mul j0, if_pos rfl]; simp only [Matrix.mul_assoc]
        _ = A.e i i0 * (B.e j j * A.e i0 i) := by rw [A.e_mul, B.e_mul, if_pos rfl, if_pos rfl]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← c, ← Matrix.mul_assoc, A.e_mul, if_pos rfl]
    simp only [e2]
    rw [← Finset.sum_mul_sum, A.e_sum, B.e_sum, Matrix.one_mul]
  have aW : ∀ a b, A.e a b * W = W * (single a b (1 : ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)) := fun a b => by
    ext r ⟨i, j, l⟩
    have e1 : (A.e a b * W) r (i, j, l) = (A.e a b * (A.e i i0 * B.e j j0 * C)) r l := rfl
    rw [e1, Matrix.mul_apply (M := W), Finset.sum_eq_single (a, j, l)]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, A.e_mul]
      by_cases h : b = i
      · subst h; simp [W, kroneckerMap_apply]
      · simp [h, kroneckerMap_apply]
    · rintro ⟨i', q⟩ - h
      by_cases h1 : i' = a
      · have : q ≠ (j, l) := fun e => h (by rw [h1, e])
        simp [kroneckerMap_apply, one_apply, this]
      · simp [kroneckerMap_apply, single_apply, Ne.symm h1]
    · simp
  have bW : ∀ a b, B.e a b * W = W * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (single a b (1 : ℂ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) := fun a b => by
    ext r ⟨i, j, l⟩
    have e1 : (B.e a b * W) r (i, j, l) = (B.e a b * (A.e i i0 * B.e j j0 * C)) r l := rfl
    rw [e1, Matrix.mul_apply (M := W), Finset.sum_eq_single (i, a, l)]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc (A.e i i0), B.e_mul]
      by_cases h : b = j
      · subst h; simp [W, kroneckerMap_apply]
      · simp [h, kroneckerMap_apply]
    · rintro ⟨i', j', l'⟩ - h
      by_cases h1 : i' = i
      · by_cases h2 : l' = l
        · have : j' ≠ a := fun e => h (by rw [h1, h2, e])
          simp [kroneckerMap_apply, single_apply, Ne.symm this]
        · simp [kroneckerMap_apply, one_apply, h2]
      · simp [kroneckerMap_apply, one_apply, h1]
    · simp
  have back : ∀ X Y, X * W = W * Y → X = W * Y * Wᴴ := fun X Y h => by rw [← h, Matrix.mul_assoc, w2, Matrix.mul_one]
  refine ⟨k, W, ?_, w1, w2, fun u => back _ _ ?_, fun v => back _ _ ?_⟩
  · have t : (W * Wᴴ).trace = (Wᴴ * W).trace := trace_mul_comm _ _
    rw [w1, w2, trace_one, trace_one, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at t
    exact_mod_cast t
  · rw [A.run_is, Matrix.sum_mul]
    conv_rhs => rw [matrix_eq_sum_single (mat1 u)]
    have k1 : (∑ i, ∑ j, single i j (mat1 u i j)) ⊗ₖ (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) = ∑ i, ∑ j, mat1 u i j • (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)) := by
      ext p q; simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, smul_eq_mul, single_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [k1, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul, aW, Matrix.mul_smul]
  · rw [B.run_is, Matrix.sum_mul]
    conv_rhs => rw [matrix_eq_sum_single (mat1 v)]
    have k1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((∑ i, ∑ j, single i j (mat1 v i j)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = ∑ i, ∑ j, mat1 v i j • ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) := by
      ext p q; simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum, smul_eq_mul, single_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp; ring
    rw [k1, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul, bW, Matrix.mul_smul]

/-! ## Ring by ring -/

/-- **a member's turns move nothing:** to turn one of its rings is to turn rings of the page, each some fixed number of times, and to move none -/
def TurnsMoveNothing (A : Held m N) : Prop := ∀ i r, ∃ t : ℕ, ∀ x, run (A.go [.inl i]) x r = Simple.turn^[t] (x r)

theorem turn_one (A : Held m N) (i : Fin m) : mat1 (A.go [.inl i]) = 1 + (I - 1) • A.e i i := by
  have d : ∀ a b, mat1 ([.inl i] : Run m) a b = if a = b then (if a = i then I else 1) else 0 := fun a b => by
    rw [show mat1 ([.inl i] : Run m) = diagonal fun a => if a = i then I else 1 by simp [mat1, line, Simple.M1], diagonal_apply]
  rw [A.run_is, ← A.e_sum]
  simp only [d, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, one_smul]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [if_pos rfl, sub_smul, one_smul]
  · intro b _ q; rw [if_neg q, sub_self]
  · simp

/-- then each ring of the page belongs to one ring of the member -/
theorem each_ring_belongs (A : Held m N) (h : TurnsMoveNothing A) : ∃ at' : Fin N → Fin m, ∀ i, A.e i i = diagonal fun r => if at' r = i then 1 else 0 := by
  choose t ht using h
  have ne : (I - 1 : ℂ) ≠ 0 := fun q => by have := congrArg im q; simp at this
  have dg : ∀ i, A.e i i = diagonal fun r => (I - 1)⁻¹ * (I ^ t i r - 1) := fun i => by
    have q : mat1 (A.go [.inl i]) = diagonal fun r => I ^ t i r := mat_ext_vec _ _ fun x => by
      rw [← vec_run]; funext r; rw [mulVec_diagonal, vec, ht i r x, val_ons]; rfl
    rw [turn_one] at q
    have : (I - 1) • A.e i i = diagonal (fun r => I ^ t i r) - 1 := by rw [← q]; abel
    rw [← inv_smul_smul₀ ne (A.e i i), this, ← diagonal_one, diagonal_sub, ← diagonal_smul]; rfl
  set c : Fin m → Fin N → ℂ := fun i r => (I - 1)⁻¹ * (I ^ t i r - 1) with hc
  have mul : ∀ i j r, c i r * c j r = if i = j then c i r else 0 := fun i j r => by
    have := A.e_mul i i j j
    rw [dg i, dg j, diagonal_mul_diagonal] at this
    have := congrFun (congrFun this r) r
    rw [diagonal_apply_eq] at this
    refine this.trans ?_
    split_ifs with q
    · subst q; rw [dg i, diagonal_apply_eq]
    · rfl
  have sum : ∀ r, ∑ i, c i r = 1 := fun r => by
    have := congrFun (congrFun A.e_sum r) r
    rw [Matrix.sum_apply, one_apply_eq] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [dg i, diagonal_apply_eq]
  have some' : ∀ r, ∃ i, c i r ≠ 0 := fun r => by
    by_contra q; push Not at q
    have := sum r; simp [q] at this
  choose at' ha using some'
  have one : ∀ r, c (at' r) r = 1 := fun r => mul_left_cancel₀ (ha r) (by rw [mul, if_pos rfl, mul_one])
  refine ⟨at', fun i => ?_⟩
  rw [dg i]; congr 1; funext r
  show c i r = _
  split_ifs with q
  · rw [← q, one]
  · have := mul (at' r) i r; rw [if_neg q, one, one_mul] at this; exact this

theorem as_it_is_turned (A : Held m N) (at' : Fin N → Fin m) (h : ∀ i, A.e i i = diagonal fun r => if at' r = i then 1 else 0) (i : Fin m) (x : Reading N) (r : Fin N) :
    run (A.go [.inl i]) x r = if at' r = i then Simple.turn (x r) else x r := by
  have q : run (A.go [.inl i]) x = fun r => if at' r = i then Simple.turn (x r) else x r := vec_injective (by
    rw [vec_run, turn_one, h i, Matrix.add_mulVec, one_mulVec, smul_mulVec]
    funext r
    rw [Pi.add_apply, Pi.smul_apply, mulVec_diagonal, vec, vec]
    split_ifs with q
    · rw [val_on, one_mul, smul_eq_mul]; ring
    · simp)
  exact congrFun q r

/-- **The rings of the page are pairs.** If the members' turns move nothing, each ring of the page belongs to one pair of their rings, and to each pair there are equally many -/
theorem the_rings_are_pairs (A : Held m N) (B : Held n N) (free : EitherOrder A B) (hA : TurnsMoveNothing A) (hB : TurnsMoveNothing B) (hm : 0 < m) (hn : 0 < n) :
    ∃ (k : ℕ) (at' : Fin N → Fin m × Fin n), N = m * n * k ∧ (∀ p, (Finset.univ.filter fun r => at' r = p).card = k) ∧
      (∀ i x r, run (A.go [.inl i]) x r = if (at' r).1 = i then Simple.turn (x r) else x r) ∧ ∀ j x r, run (B.go [.inl j]) x r = if (at' r).2 = j then Simple.turn (x r) else x r := by
  obtain ⟨a, ha⟩ := each_ring_belongs A hA; obtain ⟨b, hb⟩ := each_ring_belongs B hB
  let i0 : Fin m := ⟨0, hm⟩; let j0 : Fin n := ⟨0, hn⟩
  have c := free_units A B free
  have tr : ∀ i j, (((Finset.univ.filter fun r => (a r, b r) = (i, j)).card : ℕ) : ℂ) = (A.e i i * B.e j j).trace := fun i j => by
    rw [ha, hb, diagonal_mul_diagonal, trace_diagonal, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : a r = i <;> by_cases h2 : b r = j <;> simp [h1, h2]
  have all : ∀ i j, (A.e i i * B.e j j).trace = (A.e i0 i0 * B.e j0 j0).trace := fun i j => by
    calc (A.e i i * B.e j j).trace = ((A.e i i0 * B.e j j0) * (A.e i0 i * B.e j0 j)).trace := by
          congr 1
          calc A.e i i * B.e j j = (A.e i i0 * A.e i0 i) * (B.e j j0 * B.e j0 j) := by rw [A.e_mul, B.e_mul, if_pos rfl, if_pos rfl]
            _ = A.e i i0 * (A.e i0 i * B.e j j0) * B.e j0 j := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [c]; simp only [Matrix.mul_assoc]
      _ = ((A.e i0 i * B.e j0 j) * (A.e i i0 * B.e j j0)).trace := trace_mul_comm _ _
      _ = _ := by
          congr 1
          calc A.e i0 i * B.e j0 j * (A.e i i0 * B.e j j0) = A.e i0 i * (B.e j0 j * A.e i i0) * B.e j j0 := by simp only [Matrix.mul_assoc]
            _ = (A.e i0 i * A.e i i0) * (B.e j0 j * B.e j j0) := by rw [← c]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [A.e_mul, B.e_mul, if_pos rfl, if_pos rfl]
  have same : ∀ p : Fin m × Fin n, (Finset.univ.filter fun r => (a r, b r) = p).card = (Finset.univ.filter fun r => (a r, b r) = (i0, j0)).card := fun ⟨i, j⟩ => by
    have := (tr i j).trans ((all i j).trans (tr i0 j0).symm); exact_mod_cast this
  refine ⟨_, fun r => (a r, b r), ?_, same, fun i x r => as_it_is_turned A a ha i x r, fun j x r => as_it_is_turned B b hb j x r⟩
  have t := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin m × Fin n))) (f := fun r => (a r, b r)) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_congr rfl fun p _ => same p, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact t

/-! ## And they are so held on the page with a ring for each pair -/

theorem there_they_are (m n : ℕ) : ∃ (A : Held m (m * n)) (B : Held n (m * n)), EitherOrder A B ∧ (∀ u, AtFirst n u (A.go u)) ∧ ∀ v, AtSecond m v (B.go v) := by
  have K := k4 m n
  choose f hf using K.is_there.1
  choose g hg using K.is_there.2
  have mf : ∀ u, mat1 (f u) = beside (mat1 u) 1 := fun u => (K.is_beside_one.1 u _).1 (hf u)
  have mg : ∀ v, mat1 (g v) = beside 1 (mat1 v) := fun v => (K.is_beside_one.2 v _).1 (hg v)
  have eq : ∀ {u v : Run (m * n)}, mat1 u = mat1 v → ∀ x, run u x = run v x := fun h x => vec_injective (by rw [vec_run, vec_run, h])
  have msf : ∀ S : Merged m, mat (S.map f) = beside (mat S) 1 := fun S => by
    induction S with
    | nil => simp [mat, beside_zero_left]
    | cons u S ih => rw [List.map_cons, show ∀ (u : Run (m * n)) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], ih, mf, ← beside_add_left]; simp [mat]
  have msg : ∀ S : Merged n, mat (S.map g) = beside 1 (mat S) := fun S => by
    induction S with
    | nil => simp [mat, beside_zero_right]
    | cons u S ih => rw [List.map_cons, show ∀ (u : Run (m * n)) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], ih, mg, ← beside_add_right]; simp [mat]
  refine ⟨⟨f, fun x => eq (u := f []) (v := []) (by rw [mf, mat1_nil, beside_one, mat1_nil]) x, fun u v x => ?_, fun S S' h => ?_, fun x => ?_⟩, ⟨g, fun x => eq (u := g []) (v := []) (by rw [mg, mat1_nil, beside_one, mat1_nil]) x, fun u v x => ?_, fun S S' h => ?_, fun x => ?_⟩, fun u v x => ?_, hf, hg⟩
  · rw [← run_append]; exact eq (by rw [mat1_append, mf, mf, mf, mat1_append, beside_mul, Matrix.one_mul]) x
  · exact ((runs _).told _ _).2 (by rw [msf, msf, ((runs m).told S S').1 h])
  · rw [← knocked]; exact eq (by rw [mf, mat1_knock, mat1_knock, show (I • 1 : Matrix (Fin m) (Fin m) ℂ) = I • (1 : Matrix (Fin m) (Fin m) ℂ) from rfl]; have := beside_smul I 1 (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ); rwa [one_smul, mul_one, beside_one] at this) x
  · rw [← run_append]; exact eq (by rw [mat1_append, mg, mg, mg, mat1_append, beside_mul, Matrix.one_mul]) x
  · exact ((runs _).told _ _).2 (by rw [msg, msg, ((runs n).told S S').1 h])
  · rw [← knocked]; exact eq (by rw [mg, mat1_knock, mat1_knock]; have := beside_smul 1 I (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ); rwa [one_smul, one_mul, beside_one] at this) x
  · show run (g v) (run (f u) x) = run (f u) (run (g v) x)
    rw [← run_append, ← run_append]; exact eq (by rw [mat1_append, mat1_append, mf, mg, beside_mul, beside_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]) x

end Minimal.Stages
#print axioms Minimal.Stages.pairs_are_forced
#print axioms Minimal.Stages.the_rings_are_pairs
#print axioms Minimal.Stages.there_they_are
