/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/-!
**Three things to ask of two rings, on the minimal page.**

In the chain sections 1, 2 and 5 are said of any page on which nothing is told between members. Here
the page is given, and all that is asked is that its movers join the places. Sections 3, 4 and 6 are new.

Not said here: that a direction in space is one of the three.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace Minimal

namespace Three

open Simple

variable {n m : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}

/-! ## 1. What can be asked -/

/-- what the page's questions can ask: real sums of what one branch of merged runs weighs -/
noncomputable def asked (σ : Fin m → Equiv.Perm (Fin n)) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := Submodule.span ℝ (Set.range fun S : List (List (Step n m)) => (Ms σ S)ᴴ * Ms σ S)

/-- one direction of numbers can be asked for, whichever whole numbers it has -/
theorem line_asked (h : Joined σ) (v : Fin n → GaussianInt) : vecMulVec (fun a => (v a : ℂ)) (star fun a => (v a : ℂ)) ∈ asked σ := by
  rcases n with _ | n
  · convert (asked σ).zero_mem using 1; ext a; exact a.elim0
  obtain ⟨S, hS⟩ := Simple.twice h (of fun a b => if a = 0 then star (v b) else 0)
  have e : (Ms σ S)ᴴ * Ms σ S = (4 : ℝ) • vecMulVec (fun a => (v a : ℂ)) (star fun a => (v a : ℂ)) := by
    rw [hS, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext a b
    rw [Matrix.smul_apply, Matrix.smul_apply, mul_apply, Finset.sum_eq_single 0 (fun c _ hc => by simp [hc]) (by simp)]
    simp only [conjTranspose_apply, map_apply, of_apply, if_true, vecMulVec_apply, Pi.star_apply, Complex.real_smul, smul_eq_mul, GaussianInt.toComplex_star]
    simp; left; norm_num
  have m : (Ms σ S)ᴴ * Ms σ S ∈ asked σ := Submodule.subset_span ⟨S, rfl⟩
  rw [e] at m
  simpa using (asked σ).smul_mem (4 : ℝ)⁻¹ m

/-- one direction of numbers on two places, spread out -/
theorem spread (a b : Fin n) (c : ℂ) : vecMulVec (Pi.single a (1 : ℂ) + c • Pi.single b 1) (star (Pi.single a (1 : ℂ) + c • Pi.single b 1)) =
    Matrix.single a a 1 + Matrix.single a b (star c) + Matrix.single b a c + Matrix.single b b (c * star c) := by
  ext r s
  simp only [vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.single_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : r = a <;> by_cases h2 : r = b <;> by_cases h3 : s = a <;> by_cases h4 : s = b <;> simp_all [eq_comm]; ring

/-- **what can be asked is everything that is its own turned-over self,** and nothing else -/
theorem asked_is (h : Joined σ) (X : Matrix (Fin n) (Fin n) ℂ) : X ∈ asked σ ↔ Xᴴ = X := by
  constructor
  · intro m
    refine Submodule.span_induction (p := fun X _ => Xᴴ = X) ?_ (by simp) (fun A B _ _ a b => by rw [conjTranspose_add, a, b]) (fun r A _ a => by rw [conjTranspose_smul, a, star_trivial]) m
    rintro _ ⟨S, rfl⟩; simp
  · intro hX
    have one : ∀ (a b : Fin n) (c : GaussianInt), vecMulVec (Pi.single a (1 : ℂ) + (c : ℂ) • Pi.single b 1) (star (Pi.single a (1 : ℂ) + (c : ℂ) • Pi.single b 1)) ∈ asked σ := fun a b c => by
      convert line_asked h (Pi.single a 1 + c • Pi.single b 1) using 2 <;>
      · funext r; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Pi.star_apply, smul_eq_mul]; split_ifs <;> simp
    have diag : ∀ a : Fin n, vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single a (1 : ℂ))) ∈ asked σ := fun a => by simpa using one a a 0
    have part : ∀ (a b : Fin n) (z : ℂ), Matrix.single a b z + Matrix.single b a (star z) ∈ asked σ := fun a b z => by
      have p := one a b 1; have q := one a b ⟨0, -1⟩
      have da := diag a; have db := diag b
      rw [show (Pi.single a (1 : ℂ) : Fin n → ℂ) = Pi.single a 1 + (0 : ℂ) • Pi.single b 1 by simp, spread] at da
      rw [show (Pi.single b (1 : ℂ) : Fin n → ℂ) = Pi.single b 1 + (0 : ℂ) • Pi.single a 1 by simp, spread] at db
      rw [spread] at p q
      have e : Matrix.single a b z + Matrix.single b a (star z) =
          z.re • ((Matrix.single a a 1 + Matrix.single a b (star ((1 : GaussianInt) : ℂ)) + Matrix.single b a ((1 : GaussianInt) : ℂ) + Matrix.single b b (((1 : GaussianInt) : ℂ) * star ((1 : GaussianInt) : ℂ))) -
            (Matrix.single a a 1 + Matrix.single a b (star 0) + Matrix.single b a 0 + Matrix.single b b (0 * star 0)) -
            (Matrix.single b b 1 + Matrix.single b a (star 0) + Matrix.single a b 0 + Matrix.single a a (0 * star 0))) +
          z.im • ((Matrix.single a a 1 + Matrix.single a b (star ((⟨0, -1⟩ : GaussianInt) : ℂ)) + Matrix.single b a ((⟨0, -1⟩ : GaussianInt) : ℂ) +
              Matrix.single b b (((⟨0, -1⟩ : GaussianInt) : ℂ) * star ((⟨0, -1⟩ : GaussianInt) : ℂ))) -
            (Matrix.single a a 1 + Matrix.single a b (star 0) + Matrix.single b a 0 + Matrix.single b b (0 * star 0)) -
            (Matrix.single b b 1 + Matrix.single b a (star 0) + Matrix.single a b 0 + Matrix.single a a (0 * star 0))) := by
        have i1 : ((1 : GaussianInt) : ℂ) = 1 := by simp
        have i2 : ((⟨0, -1⟩ : GaussianInt) : ℂ) = -I := by simp [GaussianInt.toComplex_def]
        have i3 : -I * star (-I) = 1 := by simp
        rw [i1, i2, i3]
        simp only [star_one, mul_one, star_zero, mul_zero, Matrix.single_zero, add_zero]
        rw [show Matrix.single a a (1 : ℂ) + Matrix.single a b 1 + Matrix.single b a 1 + Matrix.single b b 1 - Matrix.single a a 1 - Matrix.single b b 1 = Matrix.single a b 1 + Matrix.single b a 1 by abel,
          show Matrix.single a a (1 : ℂ) + Matrix.single a b (star (-I)) + Matrix.single b a (-I) + Matrix.single b b 1 - Matrix.single a a 1 - Matrix.single b b 1 = Matrix.single a b (star (-I)) + Matrix.single b a (-I) by abel]
        simp only [smul_add, Matrix.smul_single, Complex.real_smul]
        have k1 : z = z.re * 1 + z.im * star (-I) := by simp
        have k2 : star z = z.re * 1 + z.im * (-I) := by apply Complex.ext <;> simp
        conv_lhs => rw [k2, k1]
        simp only [Matrix.single_add]
        abel_nf
        simp
      rw [e]
      exact (asked σ).add_mem ((asked σ).smul_mem _ ((asked σ).sub_mem ((asked σ).sub_mem p da) db)) ((asked σ).smul_mem _ ((asked σ).sub_mem ((asked σ).sub_mem q da) db))
    have all : X = (1 / 2 : ℝ) • ∑ a, ∑ b, (Matrix.single a b (X a b) + Matrix.single b a (star (X a b))) := by
      have s1 : ∑ a, ∑ b, Matrix.single a b (X a b) = X := (matrix_eq_sum_single X).symm
      have s2 : ∑ a, ∑ b, Matrix.single b a (star (X a b)) = X := by
        rw [Finset.sum_comm]; conv_rhs => rw [matrix_eq_sum_single X]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [← conjTranspose_apply, hX]
      simp only [Finset.sum_add_distrib, s1, s2]
      ext a b; simp; ring
    rw [all]
    exact (asked σ).smul_mem _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => part a b _)

/-- a table of real numbers for each thing that is its own turned-over self, and the other way about -/
noncomputable def table (h : Joined σ) : asked σ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun X := of fun a b => (X.1 a b).re + (X.1 a b).im
  map_add' X Y := by ext a b; simp; ring
  map_smul' r X := by ext a b; simp; ring
  invFun A := ⟨of fun a b => ((A a b + A b a) / 2 : ℝ) + ((A a b - A b a) / 2 : ℝ) * I, (asked_is h _).mpr (by
    ext a b; apply Complex.ext <;> simp [conjTranspose_apply] <;> ring)⟩
  left_inv X := by
    have hX := (asked_is h X.1).mp X.2
    apply Subtype.ext; ext a b
    have e : X.1 b a = star (X.1 a b) := by rw [← conjTranspose_apply, hX]
    apply Complex.ext
    · simp [e]; ring
    · simp [e]
  right_inv A := by ext a b; simp; ring

/-- **with `n` rings there are `n * n` independent things to ask** -/
theorem how_many (h : Joined σ) : Module.finrank ℝ (asked σ) = n * n := by
  rw [(table h).finrank_eq, Module.finrank_matrix]; simp

/-- the total, which doing nothing pays -/
noncomputable def total' (σ : Fin m → Equiv.Perm (Fin n)) : asked σ →ₗ[ℝ] ℝ where
  toFun X := X.1.trace.re
  map_add' X Y := by simp
  map_smul' r X := by simp

/-- what is left to ask once the total is set aside -/
noncomputable def beyond (σ : Fin m → Equiv.Perm (Fin n)) : Submodule ℝ (asked σ) := LinearMap.ker (total' σ)

/-- **beyond the total there are `n * n - 1`** -/
theorem beyond_the_total (h : Joined σ) (hn : 1 ≤ n) : Module.finrank ℝ (beyond σ) + 1 = n * n := by
  have : Module.Finite ℝ (asked σ) := Module.Finite.equiv (table h).symm
  have onto : LinearMap.range (total' σ) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro r
    refine ⟨⟨((r / n : ℝ) : ℂ) • 1, (asked_is h _).mpr (by simp [conjTranspose_smul])⟩, ?_⟩
    have : (n : ℝ) ≠ 0 := by positivity
    show (((r / n : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).trace.re = r
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, re_ofReal_mul]; simp; field_simp
  have := LinearMap.finrank_range_add_finrank_ker (total' σ)
  rw [onto, finrank_top, Module.finrank_self, how_many h] at this
  show Module.finrank ℝ (LinearMap.ker (total' σ)) + 1 = n * n
  omega

/-- **Three comes from two.** There are three independent things to ask beyond the total when two rings are read, and for no other number -/
theorem three_exactly_for_two (h : Joined σ) (hn : 1 ≤ n) : Module.finrank ℝ (beyond σ) = 3 ↔ n = 2 := by
  have := beyond_the_total h hn
  constructor
  · intro e; rw [e] at this; nlinarith
  · rintro rfl; omega

/-! ## 2. The three, for two rings, and what a run does to them -/

/-- **the three things to ask of two rings:** which of the two, how far the two are in step, and how far they are when the one has gone a quarter turn on -/
def three (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ := ![(X 0 0).re - (X 1 1).re, 2 * (X 0 1).re, -(2 * (X 0 1).im)]

theorem adj_two {X : Matrix (Fin 2) (Fin 2) ℂ} (h : Xᴴ = X) : X 1 0 = star (X 0 1) ∧ (X 0 0).im = 0 ∧ (X 1 1).im = 0 := by
  have e : ∀ a b, star (X b a) = X a b := fun a b => congrFun (congrFun h a) b
  refine ⟨(e 1 0).symm, ?_, ?_⟩
  · have := congrArg im (e 0 0); simp at this; linarith
  · have := congrArg im (e 1 1); simp at this; linarith

/-- the total and the three are all there is -/
theorem all_there_is {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) (t : X.trace.re = Y.trace.re) (e : three X = three Y) : X = Y := by
  obtain ⟨a, b, c⟩ := adj_two hX; obtain ⟨a', b', c'⟩ := adj_two hY
  have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
  simp only [three, cons_val_zero, cons_val_one, cons_val] at e0 e1 e2
  rw [trace_fin_two, trace_fin_two, add_re, add_re] at t
  have k : X 0 1 = Y 0 1 := Complex.ext (by linarith) (by linarith)
  ext i j; fin_cases i <;> fin_cases j
  · exact Complex.ext (by simp only [Fin.zero_eta]; linarith) (by simp only [Fin.zero_eta]; linarith)
  · exact k
  · show X 1 0 = Y 1 0; rw [a, a', k]
  · exact Complex.ext (by simp only [Fin.mk_one]; linarith) (by simp only [Fin.mk_one]; linarith)

theorem lengths {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) : three X ⬝ᵥ three Y = 2 * (X * Y).trace.re - X.trace.re * Y.trace.re := by
  obtain ⟨a, b, c⟩ := adj_two hX; obtain ⟨a', b', c'⟩ := adj_two hY
  simp only [dotProduct, Fin.sum_univ_three, three, cons_val_zero, cons_val_one, cons_val, trace_fin_two, mul_apply, Fin.sum_univ_two, a, a', add_re, mul_re, b, c, b', c']
  simp; ring

theorem hands {X Y Z : Matrix (Fin 2) (Fin 2) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) (hZ : Zᴴ = Z) : (of ![three X, three Y, three Z]).det = 4 * (X * Y * Z).trace.im := by
  obtain ⟨a, b, c⟩ := adj_two hX; obtain ⟨a', b', c'⟩ := adj_two hY; obtain ⟨a'', b'', c''⟩ := adj_two hZ
  simp only [det_fin_three, of_apply, three, cons_val_zero, cons_val_one, cons_val, trace_fin_two, mul_apply, Fin.sum_univ_two, a, a', a'', add_re, add_im, mul_re, mul_im, b, c, b', c', b'', c'']
  simp; ring

/-- **a run turns the three about and does nothing else to them:** the total stays, every length and angle stays, and right hand stays right hand -/
theorem a_run_turns_the_three (σ : Fin m → Equiv.Perm (Fin 2)) (u : List (Step 2 m)) {X Y Z : Matrix (Fin 2) (Fin 2) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) (hZ : Zᴴ = Z) :
    let g := fun X => M σ u * X * (M σ u)ᴴ
    (g X).trace = X.trace ∧ three (g X) ⬝ᵥ three (g Y) = three X ⬝ᵥ three Y ∧ (of ![three (g X), three (g Y), three (g Z)]).det = (of ![three X, three Y, three Z]).det := by
  intro g
  have k := run_unitary σ u
  have adj : ∀ {X : Matrix (Fin 2) (Fin 2) ℂ}, Xᴴ = X → (g X)ᴴ = g X := fun {X} hX => by simp only [g, conjTranspose_mul, conjTranspose_conjTranspose, hX, Matrix.mul_assoc]
  have mul : ∀ X Y, g X * g Y = g (X * Y) := fun X Y => by
    calc g X * g Y = M σ u * X * ((M σ u)ᴴ * M σ u) * Y * (M σ u)ᴴ := by simp only [g, Matrix.mul_assoc]
      _ = g (X * Y) := by rw [k, Matrix.mul_one]; simp only [g, Matrix.mul_assoc]
  have tr : ∀ X, (g X).trace = X.trace := fun X => by simp only [g]; rw [trace_mul_comm, ← Matrix.mul_assoc, k, Matrix.one_mul]
  exact ⟨tr X, by rw [lengths (adj hX) (adj hY), lengths hX hY, mul, tr, tr, tr], by rw [hands (adj hX) (adj hY) (adj hZ), hands hX hY hZ, mul, mul, tr]⟩

/-- the common knock is not seen in the three -/
theorem the_common_knock_is_not_seen (X : Matrix (Fin 2) (Fin 2) ℂ) : (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X * (I • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = X := by
  rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; simp

/-- **no one of the three is special.** Runs merged carry each of them to the next, and the third back to the first -/
theorem none_is_special {σ : Fin m → Equiv.Perm (Fin 2)} (h : Joined σ) :
    ∃ S : List (List (Step 2 m)), ∀ X, Xᴴ = X → three (Ms σ S * X * (Ms σ S)ᴴ) = (8 : ℝ) • ![three X 2, three X 0, three X 1] := by
  obtain ⟨S, hS⟩ := Simple.twice h !![1, ⟨0, -1⟩; 1, ⟨0, 1⟩]
  refine ⟨S, fun X hX => ?_⟩
  obtain ⟨a, b, c⟩ := adj_two hX
  have m : Ms σ S = !![2, -(2 * I); 2, 2 * I] := by rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [GaussianInt.toComplex_def]
  rw [m]
  ext i; fin_cases i <;> simp [three, vecMul, dotProduct, mul_apply, Fin.sum_univ_two, a, b, c] <;> ring

/-! ## 3. A direction of the three, and how often the answer is yes -/

/-- the question that points along `u` -/
noncomputable def along (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![((1 + u 0) / 2 : ℝ), (u 1 / 2 : ℝ) - (u 2 / 2 : ℝ) * I; (u 1 / 2 : ℝ) + (u 2 / 2 : ℝ) * I, ((1 - u 0) / 2 : ℝ)]

theorem along_adj (u : Fin 3 → ℝ) : (along u)ᴴ = along u := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [along]
theorem along_trace (u : Fin 3 → ℝ) : (along u).trace = 1 := by rw [trace_fin_two]; apply Complex.ext <;> simp [along]; ring
theorem along_three (u : Fin 3 → ℝ) : three (along u) = u := by ext i; fin_cases i <;> simp [three, along] <;> ring

theorem along_twice {u : Fin 3 → ℝ} (h : u ⬝ᵥ u = 1) : along u * along u = along u := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [along, mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem along_pos {u : Fin 3 → ℝ} (h : u ⬝ᵥ u = 1) : (along u).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (along u); rwa [along_adj, along_twice h] at this

/-- **every state of two rings points somewhere in a ball.** Its three numbers have a length of one at most -/
theorem in_the_ball {F : List (List (Bits 2))} (h : Live F) : three (ρ F) ⬝ᵥ three (ρ F) ≤ 1 := by
  obtain ⟨p, t⟩ := ρ_is h
  have a : (ρ F)ᴴ = ρ F := p.1
  obtain ⟨x, y, w⟩ := adj_two a
  have d : 0 ≤ ((ρ F).det).re := (Complex.le_def.mp p.det_nonneg).1
  have t' := congrArg re t
  rw [trace_fin_two, add_re, one_re] at t'
  rw [det_fin_two, x] at d
  simp [y, w] at d
  simp only [dotProduct, Fin.sum_univ_three, three, cons_val_zero, cons_val_one, cons_val]
  nlinarith

/-- and of one just, for one heap by itself -/
theorem one_heap_on_the_ball {H : List (Bits 2)} (h : zs H ≠ 0) : three (ρ [H]) ⬝ᵥ three (ρ [H]) = 1 := by
  have lv : Live [H] := ⟨H, by simp, h⟩
  obtain ⟨p, t⟩ := ρ_is lv
  have a : (ρ [H])ᴴ = ρ [H] := p.1
  have sq : (ρ [H] * ρ [H]) = ρ [H] := by
    have r : raw [H] = vecMulVec (zs H) (star (zs H)) := by simp [raw]
    have nz := (live_iff [H]).mp lv
    rw [show ρ [H] = (raw [H]).trace⁻¹ • raw [H] from rfl, smul_mul_smul_comm, r, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_comm (star (zs H))]
    rw [r, trace_vecMulVec] at nz
    ext i j; simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Pi.smul_apply]; field_simp
  rw [lengths a a, sq, t]; norm_num

/-- **the half-angle law.** Point a state along `s`, and ask along `u`. The answer is yes in a share of `(1 + s · u) / 2`: always when the two agree, never counted when they are opposite, and half of
the whole when they are square to one another -/
theorem the_half_angle {F : List (List (Bits 2))} (h : Live F) (u : Fin 3 → ℝ) : (ρ F * along u).trace.re = (1 + three (ρ F) ⬝ᵥ u) / 2 := by
  obtain ⟨p, t⟩ := ρ_is h
  have := lengths (X := ρ F) (Y := along u) p.1 (along_adj u)
  rw [along_three, t, along_trace] at this
  simp at this; linarith

/-- **every direction can be had, as closely as one asks,** by a state of the two rings -/
theorem every_direction {u : Fin 3 → ℝ} (h : u ⬝ᵥ u = 1) (δ : ℝ) (hδ : 0 < δ) : ∃ F : List (List (Bits 2)), Live F ∧ ∀ i, |three (ρ F) i - u i| < δ := by
  obtain ⟨F, lv, near⟩ := every_state (along u) (along_pos h) (along_trace u) (δ / 4) (by positivity)
  refine ⟨F, lv, fun i => ?_⟩
  have g : ∀ a b, |((ρ F a b).re - (along u a b).re)| < δ / 4 ∧ |((ρ F a b).im - (along u a b).im)| < δ / 4 := fun a b =>
    ⟨by have := (Complex.abs_re_le_norm (ρ F a b - along u a b)).trans_lt (near a b); rwa [sub_re] at this, by have := (Complex.abs_im_le_norm (ρ F a b - along u a b)).trans_lt (near a b); rwa [sub_im] at this⟩
  have e := congrFun (along_three u) i
  rw [← e]
  have g0 := abs_lt.mp (g 0 0).1; have g1 := abs_lt.mp (g 1 1).1; have g2 := abs_lt.mp (g 0 1).1; have g3 := abs_lt.mp (g 0 1).2
  fin_cases i <;> simp only [three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val] <;> rw [abs_lt] <;> constructor <;> linarith [g0.1, g0.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]

/-- **and every such question can be asked, as closely as one asks,** with the half-angle law for its share, on all states at once -/
theorem every_question {σ : Fin m → Equiv.Perm (Fin 2)} (h : Joined σ) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (yes no : List (List (List (Step 2 m)))), 1 ≤ N ∧ (∀ F, Live F → share σ N yes F + share σ N no F = 1) ∧ ∀ F, Live F → |share σ N yes F - (1 + three (ρ F) ⬝ᵥ u) / 2| < δ := by
  have p2 : (along fun i => -u i).PosSemidef := along_pos (by simpa [dotProduct] using hu)
  have one : along u + along (fun i => -u i) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [along] <;> ring
  obtain ⟨N, E, h1, h2, h3⟩ := (the_simple_model σ h).measurements 1 ![along u, along fun i => -u i] (by intro x; fin_cases x; exacts [along_pos hu, p2]) (by simpa [Fin.sum_univ_two] using one) δ hδ
  refine ⟨N, E 0, E 1, h1, fun F hF => by simpa [Fin.sum_univ_two] using h2 F hF, fun F hF => ?_⟩
  have := h3 F hF 0; rwa [cons_val_zero, the_half_angle hF] at this

/-! ## 4. Three questions settle the state of two rings -/

/-- **three questions settle it.** There are three questions of two rings such that two states which answer those alike answer every question alike -/
theorem three_questions_settle {σ : Fin m → Equiv.Perm (Fin 2)} (h : Joined σ) : ∃ Q : Fin 3 → List (List (List (Step 2 m))), ∀ F G : List (List (Bits 2)), Live F → Live G →
    (∀ i, share σ 1 (Q i) F = share σ 1 (Q i) G) → ∀ N E, share σ N E F = share σ N E G := by
  have reads : ∀ N E F, share σ N E F = (ρ F * A σ N E).trace.re := fun N E F => by rw [← share_is, ofReal_re]
  have q : ∀ x y : GaussianInt, ∃ E : List (List (List (Step 2 m))), A σ 1 E = (4 : ℂ) • !![star (x : ℂ) * x, star (x : ℂ) * y; star (y : ℂ) * x, star (y : ℂ) * y] := fun x y => by
    obtain ⟨S, hS⟩ := Simple.twice h !![x, y; 0, 0]
    refine ⟨[S], ?_⟩
    simp only [A, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hS]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring
  obtain ⟨E0, h0⟩ := q 1 0; obtain ⟨E1, h1⟩ := q 1 1; obtain ⟨E2, h2⟩ := q 1 ⟨0, 1⟩
  refine ⟨![E0, E1, E2], fun F G hF hG same N E => ?_⟩
  have dF := ρ_is hF; have dG := ρ_is hG
  have aF : (ρ F)ᴴ = ρ F := dF.1.1; have aG : (ρ G)ᴴ = ρ G := dG.1.1
  obtain ⟨a, b, c⟩ := adj_two aF; obtain ⟨a', b', c'⟩ := adj_two aG
  have s0 := same 0; have s1 := same 1; have s2 := same 2
  simp only [cons_val_zero, cons_val_one, cons_val] at s0 s1 s2
  rw [reads, reads, h0] at s0; rw [reads, reads, h1] at s1; rw [reads, reads, h2] at s2
  have t1 := congrArg re dF.2; have t2 := congrArg re dG.2
  rw [trace_fin_two] at t1 t2
  simp [trace_fin_two, mul_apply, Fin.sum_univ_two, a, a', b, c, b', c', GaussianInt.toComplex_def] at s0 s1 s2 t1 t2
  have : ρ F = ρ G := all_there_is aF aG (by rw [dF.2, dG.2]) (by ext i; fin_cases i <;> simp [three] <;> linarith)
  rw [reads, reads, this]

/-! ## 5. Without the quarter turn there are two -/

/-- real sums of what merged runs would weigh if a knock were a half turn, so that every number is a real one -/
noncomputable def askedHalf : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Submodule.span ℝ (Set.range fun G : Matrix (Fin 2) (Fin 2) ℤ => (G.map (fun z : ℤ => (z : ℝ)))ᵀ * G.map (fun z : ℤ => (z : ℝ)))

theorem askedHalf_is (X : Matrix (Fin 2) (Fin 2) ℝ) : X ∈ askedHalf ↔ Xᵀ = X := by
  constructor
  · intro m
    refine Submodule.span_induction (p := fun X _ => Xᵀ = X) ?_ (by simp) (fun A B _ _ a b => by rw [transpose_add, a, b]) (fun r A _ a => by rw [transpose_smul, a]) m
    rintro _ ⟨S, rfl⟩; simp
  · intro h
    have e : X 1 0 = X 0 1 := congrFun (congrFun h 0) 1
    have q : ∀ x y : ℤ, !![(x * x : ℝ), x * y; y * x, y * y] ∈ askedHalf := fun x y => Submodule.subset_span ⟨!![x, y; 0, 0], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]⟩
    have : X = (X 0 0 - X 0 1) • !![((1 : ℤ) * (1 : ℤ) : ℝ), (1 : ℤ) * (0 : ℤ); (0 : ℤ) * (1 : ℤ), (0 : ℤ) * (0 : ℤ)] + (X 1 1 - X 0 1) • !![((0 : ℤ) * (0 : ℤ) : ℝ), (0 : ℤ) * (1 : ℤ); (1 : ℤ) * (0 : ℤ), (1 : ℤ) * (1 : ℤ)] +
        X 0 1 • !![((1 : ℤ) * (1 : ℤ) : ℝ), (1 : ℤ) * (1 : ℤ); (1 : ℤ) * (1 : ℤ), (1 : ℤ) * (1 : ℤ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e]
    rw [this]
    exact askedHalf.add_mem (askedHalf.add_mem (askedHalf.smul_mem _ (q 1 0)) (askedHalf.smul_mem _ (q 0 1))) (askedHalf.smul_mem _ (q 1 1))

noncomputable def threeHalf : askedHalf ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![X.1 0 0, X.1 1 1, X.1 0 1]
  map_add' X Y := by ext i; fin_cases i <;> simp
  map_smul' r X := by ext i; fin_cases i <;> simp
  invFun v := ⟨!![v 0, v 2; v 2, v 1], (askedHalf_is _).mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  left_inv X := by
    have e : X.1 1 0 = X.1 0 1 := congrFun (congrFun ((askedHalf_is X.1).mp X.2) 0) 1
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [e]
  right_inv v := by ext i; fin_cases i <;> simp

/-- **without the quarter turn there are two and not three.** Two rings whose knock is a half turn have the total and two things more to ask -/
theorem without_the_quarter_turn : Module.finrank ℝ (LinearMap.ker ((traceLinearMap (Fin 2) ℝ ℝ).domRestrict askedHalf)) = 2 := by
  have : Module.Finite ℝ askedHalf := Module.Finite.equiv threeHalf.symm
  have d : Module.finrank ℝ askedHalf = 3 := by rw [threeHalf.finrank_eq]; simp
  have onto : LinearMap.range ((traceLinearMap (Fin 2) ℝ ℝ).domRestrict askedHalf) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro r
    refine ⟨⟨(r / 2) • 1, (askedHalf_is _).mpr (by simp)⟩, ?_⟩
    simp [LinearMap.domRestrict_apply]
  have := LinearMap.finrank_range_add_finrank_ker ((traceLinearMap (Fin 2) ℝ ℝ).domRestrict askedHalf)
  rw [onto, finrank_top, Module.finrank_self, d] at this
  omega

/-! ## 6. On the page -/

/-- **The page with a mover for each exchange, and `n` rings read.** What is asked of it has `n * n - 1` independent things in it beyond the total, so three for two rings and for no other number. With
two, every direction of the three can be had and asked, with the half-angle law. And the page reads as its runs say -/
theorem three_on_the_minimal_page (n : ℕ) (hn : 1 ≤ n) :
    (Module.finrank ℝ (beyond (everyExchange n)) + 1 = n * n) ∧ (Module.finrank ℝ (beyond (everyExchange n)) = 3 ↔ n = 2) ∧
      ∀ (u : List (Step n (n * n))) (x : Bits n), (run (everyExchange (n + 1)) (u.map (onPage fun i => finProdFinEquiv ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2.succ))) (blank x)).reads = steps (everyExchange n) u x :=
  ⟨beyond_the_total (every_exchange_joins n) hn, three_exactly_for_two (every_exchange_joins n) hn, (the_page_has_the_form n).2⟩

end Three

end Minimal

#print axioms Minimal.Three.asked_is
#print axioms Minimal.Three.how_many
#print axioms Minimal.Three.beyond_the_total
#print axioms Minimal.Three.three_exactly_for_two
#print axioms Minimal.Three.a_run_turns_the_three
#print axioms Minimal.Three.none_is_special
#print axioms Minimal.Three.in_the_ball
#print axioms Minimal.Three.one_heap_on_the_ball
#print axioms Minimal.Three.the_half_angle
#print axioms Minimal.Three.every_direction
#print axioms Minimal.Three.every_question
#print axioms Minimal.Three.three_questions_settle
#print axioms Minimal.Three.without_the_quarter_turn
#print axioms Minimal.Three.three_on_the_minimal_page
