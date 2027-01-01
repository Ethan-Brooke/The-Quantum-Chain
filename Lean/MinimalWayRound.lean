/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalGoes
import OneGrid

/-!
# What the way round can tell, and what it cannot

1. *Three, from both sides.* If every direction is told by a question of the two rings, and every question by a direction, space has three dimensions.
2. *All turned at once, nothing tells.* To put `-i` for `i` everywhere changes no share.
3. *On the grid,* there and back, a thing that turns the other way round goes just as ours does with its rings numbered from place to place. So on a grid no record of places tells the two apart.

The file uses `MinimalGoes` and `OneGrid`.
-/

set_option autoImplicit false

open Matrix Complex

namespace Minimal.Goes

open Three (along)

/-! ## 1. Three, from both sides -/

section space
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Module ℝ V] {S : Finset V} {A : V → Matrix (Fin 2) (Fin 2) ℂ}

/-- **every question is told by a direction.** Whatever is asked of the two rings, there is a direction in which how the thing goes is that question, up to what goes alike for all -/
def EveryQuestion (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∀ u : Fin 3 → ℝ, ∃ p : V →ₗ[ℝ] ℝ, arrow S A p = u

/-- **1. Three, and just three.** Let every direction be told by a question of the rings, and every question of the rings by a direction. Then space has three dimensions. And in a space of three it can be so -/
theorem three_from_both_sides [FiniteDimensional ℝ V] :
    (∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ (∀ p, p ≠ 0 → ¬ NoSay S A p) ∧ EveryQuestion S A) ↔ Module.finrank ℝ V = 3 := by
  rw [← why_three]
  refine exists_congr fun S => exists_congr fun A => and_congr_right fun k => and_congr_right fun _ => ?_
  rw [hidden_iff k, not_not]; rfl

omit [DecidableEq V] in
/-- with fewer than three, some question of the rings is told by no direction -/
theorem with_fewer_a_question_is_left [FiniteDimensional ℝ V] (few : Module.finrank ℝ V < 3) : ¬ EveryQuestion S A := by
  intro e
  have b := LinearMap.finrank_le_finrank_of_surjective (f := arrow S A) e
  rw [show Module.finrank ℝ (V →ₗ[ℝ] ℝ) = Module.finrank ℝ V from Subspace.dual_finrank_eq] at b; simp at b; omega

end space

/-! ## 2. All turned at once -/

/-- **2. All turned at once, nothing tells.** Put `-i` for `i` in all that is done and in the thing as well. As much of it comes to each place as did -/
theorem all_turned_nothing_tells {n : ℕ} {X : Type*} (W : Matrix (X × Fin n) (X × Fin n) ℂ) (x y : X) (a : Fin n → ℂ) : comes (W.map star) x y (star a) = comes W x y a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∑ j, W.map star (y, i) (x, j) * star a j = (starRingEnd ℂ) (∑ j, W (y, i) (x, j) * a j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl
  rw [e, normSq_conj]

end Minimal.Goes

namespace Minimal

open Three (along)

/-! ## 3. On the grid -/

/-- what is at every place at once -/
abbrev Field := (Fin 3 → ℤ) → Fin 2 → ℂ

/-- a run of hops on the grid, the last of the list first -/
noncomputable def goesOn (L : List (Fin 3)) (ψ : Field) : Field := L.foldr (hopOn axes) ψ

/-- **there and back:** a hop along each axis in turn, and then in turn back again -/
def thereAndBack : List (Fin 3) := [0, 1, 2, 2, 1, 0]

/-- the thing with `-i` for `i` -/
def mirror (ψ : Field) : Field := fun t i => star (ψ t i)

/-- what a thing does whose rings turn the other way round, beside things that turn as ours: the same run with `-i` for `i` in it -/
noncomputable def otherWayRound (L : List (Fin 3)) (ψ : Field) : Field := mirror (goesOn L (mirror ψ))

/-- **the rings numbered from place to place:** one quarter turn more for each place along the second axis -/
noncomputable def numbered (ψ : Field) : Field := fun t => (I ^ (t 1)) • ψ t

/-- the question of the second axis, asked at every place -/
noncomputable def asked (ψ : Field) : Field := fun t => ask (axes 1) *ᵥ ψ t

theorem hop_at (a : Fin 3) (ψ : Field) (t : Fin 3 → ℤ) : hopOn axes a ψ t = along (axes a) *ᵥ ψ (t - Pi.single a 1) + (1 - along (axes a)) *ᵥ ψ (t + Pi.single a 1) := by
  simp [hopOn, ans]

theorem hop_smul (a : Fin 3) (c : ℂ) (ψ : Field) : hopOn axes a (c • ψ) = c • hopOn axes a ψ := by
  funext t; rw [Pi.smul_apply, hop_at, hop_at, Pi.smul_apply, Pi.smul_apply, mulVec_smul, mulVec_smul, smul_add]

/-- along the other two axes the numbers are the same, and the hop goes by them -/
theorem numbered_past (a : Fin 3) (h : a ≠ 1) (ψ : Field) : hopOn axes a (numbered ψ) = numbered (hopOn axes a ψ) := by
  funext t
  rw [numbered, hop_at, hop_at]; simp only [numbered]
  have e : (t - (Pi.single a 1 : Fin 3 → ℤ)) 1 = t 1 := by simp [Pi.single_eq_of_ne h.symm]
  have f : (t + (Pi.single a 1 : Fin 3 → ℤ)) 1 = t 1 := by simp [Pi.single_eq_of_ne h.symm]
  rw [e, f, mulVec_smul, mulVec_smul, smul_add]

/-- along the second, a hop picks up its question -/
theorem numbered_along (ψ : Field) : hopOn axes 1 (numbered ψ) = (-I) • numbered (asked (hopOn axes 1 ψ)) := by
  have u := Three.along_twice (axes_unit 1)
  have k1 : ask (axes 1) * along (axes 1) = along (axes 1) := by rw [ask_is, Matrix.sub_mul, Matrix.smul_mul, u, Matrix.one_mul, two_smul, add_sub_cancel_right]
  have k2 : ask (axes 1) * (1 - along (axes 1)) = -(1 - along (axes 1)) := by rw [Matrix.mul_sub, k1, Matrix.mul_one, ask_is, two_smul]; abel
  funext t
  simp only [numbered, asked, Pi.smul_apply, hop_at]
  have e : (t - (Pi.single 1 1 : Fin 3 → ℤ)) 1 = t 1 - 1 := by simp
  have f : (t + (Pi.single 1 1 : Fin 3 → ℤ)) 1 = t 1 + 1 := by simp
  rw [e, f, zpow_sub_one₀ I_ne_zero, zpow_add_one₀ I_ne_zero, inv_I, mulVec_smul, mulVec_smul, mulVec_add, mulVec_mulVec, mulVec_mulVec, k1, k2, neg_mulVec]
  module

theorem ask_sq (a : Fin 3) : ask (axes a) * ask (axes a) = 1 := by
  have := ask_twice (axes a) (axes a)
  rw [axes_unit a] at this
  have h2 : (2 : ℂ) • (ask (axes a) * ask (axes a)) = (2 : ℂ) • 1 := by rw [two_smul, this]; norm_num
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h2

theorem asked_twice (ψ : Field) : asked (asked ψ) = ψ := by
  funext t; rw [asked, asked, mulVec_mulVec, ask_sq, one_mulVec]

theorem asked_past (ψ : Field) : asked (hopOn axes 1 ψ) = hopOn axes 1 (asked ψ) := by
  funext t; simp only [asked, hop_at]
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  have c : ask (axes 1) * along (axes 1) = along (axes 1) * ask (axes 1) := by rw [ask_is, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, c, Matrix.one_mul, Matrix.mul_one]

theorem mirror_hop (a : Fin 3) (ψ : Field) (t : Fin 3 → ℤ) : mirror (hopOn axes a (mirror ψ)) t = (along (axes a)).map star *ᵥ ψ (t - Pi.single a 1) + (1 - along (axes a)).map star *ᵥ ψ (t + Pi.single a 1) := by
  funext i; rw [mirror, hop_at]; simp [mulVec, dotProduct, mirror]

theorem mirror_same (a : Fin 3) (h : a ≠ 2) (ψ : Field) : mirror (hopOn axes a (mirror ψ)) = hopOn axes a ψ := by
  have e : (along (axes a)).map star = along (axes a) := by
    ext i j; fin_cases a <;> first | exact absurd rfl h | (fin_cases i <;> fin_cases j <;> simp [along, axes, map_ofNat])
  have f : (1 - along (axes a)).map star = 1 - along (axes a) := by rw [Matrix.map_sub star (fun x y => star_sub x y), e, Matrix.map_one star (star_zero _) (star_one _)]
  funext t; rw [mirror_hop, hop_at, e, f]

theorem mirror_third (ψ : Field) : mirror (hopOn axes 2 (mirror ψ)) = asked (hopOn axes 2 (asked ψ)) := by
  have e : (along (axes 2)).map star = ask (axes 1) * along (axes 2) * ask (axes 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [along, ask, axes, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  have f : (1 - along (axes 2)).map star = ask (axes 1) * (1 - along (axes 2)) * ask (axes 1) := by
    rw [Matrix.map_sub star (fun x y => star_sub x y), e, Matrix.map_one star (star_zero _) (star_one _), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ask_sq]
  funext t; rw [mirror_hop, e, f]; simp only [asked, hop_at]
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]

theorem mirror_mirror (ψ : Field) : mirror (mirror ψ) = ψ := by funext t i; simp [mirror]

/-- **3. On the grid the way round is hidden from place to place.** Let a thing turn the other way round, beside things that turn as ours do. Taken there and back, it goes just as ours does whose rings are numbered from place to place, but for one sign the same everywhere -/
theorem as_ours_numbered (ψ : Field) : goesOn thereAndBack (numbered ψ) = -numbered (otherWayRound thereAndBack ψ) := by
  have R : otherWayRound thereAndBack ψ = hopOn axes 0 (hopOn axes 1 (asked (hopOn axes 2 (hopOn axes 2 (asked (hopOn axes 1 (hopOn axes 0 ψ))))))) := by
    simp only [otherWayRound, goesOn, thereAndBack, List.foldr]
    have s : ∀ a, a ≠ 2 → ∀ φ, mirror (hopOn axes a φ) = hopOn axes a (mirror φ) := fun a h φ => by
      have := mirror_same a h (mirror φ); rwa [mirror_mirror] at this
    have s2 : ∀ φ, mirror (hopOn axes 2 φ) = asked (hopOn axes 2 (asked (mirror φ))) := fun φ => by
      have := mirror_third (mirror φ); rwa [mirror_mirror] at this
    rw [s 0 (by decide), s 1 (by decide), s2, s2, s 1 (by decide), s 0 (by decide), mirror_mirror, asked_twice]
  have m1 : ∀ φ, numbered ((-I) • φ) = (-I) • numbered φ := fun φ => by funext t; simp only [numbered, Pi.smul_apply]; rw [smul_comm]
  rw [R]; simp only [goesOn, thereAndBack, List.foldr]
  rw [numbered_past 0 (by decide), numbered_along, hop_smul, numbered_past 2 (by decide), hop_smul, numbered_past 2 (by decide), hop_smul, numbered_along, hop_smul, hop_smul, numbered_past 0 (by decide), asked_past, smul_smul, neg_mul_neg, I_mul_I, neg_one_smul]

/-- so there is as much of the one at every place as there is of the other, after a round. And no record of places tells them apart -/
theorem as_much_at_every_place (ψ : Field) (t : Fin 3 → ℤ) (i : Fin 2) :
    normSq (goesOn thereAndBack (numbered ψ) t i) = normSq (otherWayRound thereAndBack ψ t i) := by
  rw [as_ours_numbered, Pi.neg_apply, Pi.neg_apply, normSq_neg, numbered, Pi.smul_apply, smul_eq_mul, normSq_mul, map_zpow₀, normSq_I, _root_.one_zpow, one_mul]

/-- and after any number of rounds -/
theorem round_after_round (k : ℕ) (ψ : Field) (t : Fin 3 → ℤ) (i : Fin 2) :
    normSq ((goesOn thereAndBack)^[k] (numbered ψ) t i) = normSq ((otherWayRound thereAndBack)^[k] ψ t i) := by
  have neg : ∀ φ : Field, goesOn thereAndBack (-φ) = -goesOn thereAndBack φ := fun φ => by
    have h : ∀ a (φ : Field), hopOn axes a (-φ) = -hopOn axes a φ := fun a φ => by have := hop_smul a (-1) φ; simpa using this
    simp only [goesOn, thereAndBack, List.foldr, h]
  have e : ∀ k φ, ∃ s : ℂ, normSq s = 1 ∧ (goesOn thereAndBack)^[k] (numbered φ) = s • numbered ((otherWayRound thereAndBack)^[k] φ) := by
    intro k; induction k with
    | zero => intro φ; exact ⟨1, by simp, by simp⟩
    | succ k ih =>
      intro φ
      obtain ⟨s, hs, e⟩ := ih (otherWayRound thereAndBack φ)
      have negs : ∀ j φ, (goesOn thereAndBack)^[j] (-φ) = -(goesOn thereAndBack)^[j] φ := by
        intro j; induction j with
        | zero => intro φ; rfl
        | succ j ihj => intro φ; rw [Function.iterate_succ_apply, neg, ihj, Function.iterate_succ_apply]
      exact ⟨-s, by rw [normSq_neg, hs], by rw [Function.iterate_succ_apply, as_ours_numbered, negs, e, neg_smul, Function.iterate_succ_apply]⟩
  obtain ⟨s, hs, e⟩ := e k ψ
  rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, normSq_mul, hs, one_mul, numbered, Pi.smul_apply, smul_eq_mul, normSq_mul, map_zpow₀, normSq_I, _root_.one_zpow, one_mul]

/-- **4. In one order it is the same.** A wave with a quarter turn more to each place along all three axes is turned as the other way round turns it, but for a change of the two rings that is the same everywhere, and a sign -/
theorem in_one_order_too (a b c : ℝ) : hop (axes 0) (a + Real.pi / 2) * hop (axes 1) (b + Real.pi / 2) * hop (axes 2) (c + Real.pi / 2)
    = -(ask (axes 0) * (hop (axes 0) (-a) * hop (axes 1) (-b) * hop (axes 2) (-c)).map star * ask (axes 0)) := by
  have M : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (X * Y).map star = X.map star * Y.map star := fun X Y => by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : (hop (axes 0) (-a)).map star = hop (axes 0) a := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hop, ask, axes]
  have h1 : (hop (axes 1) (-b)).map star = hop (axes 1) b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hop, ask, axes]
  have h2 : (hop (axes 2) (-c)).map star = hop (axes 2) (-c) := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hop, ask, axes]
  have e0 : ∀ p : ℝ, hop (axes 0) p = !![(Real.cos p : ℂ) - Real.sin p * I, 0; 0, Real.cos p + Real.sin p * I] := fun p => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hop, ask, axes]
  have e1 : ∀ p : ℝ, hop (axes 1) p = !![(Real.cos p : ℂ), -(Real.sin p * I); -(Real.sin p * I), Real.cos p] := fun p => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hop, ask, axes]
  have e2 : ∀ p : ℝ, hop (axes 2) p = !![(Real.cos p : ℂ), -(Real.sin p : ℂ); Real.sin p, Real.cos p] := fun p => by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hop, ask, axes]
  have k : ask (axes 0) = !![1, 0; 0, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [ask, axes]
  rw [M, M, h0, h1, h2, e0, e0, e1, e1, e2, e2, k]
  simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_neg, Matrix.mul_fin_two]
  generalize Real.cos a = ca, Real.cos b = cb, Real.cos c = cc, Real.sin a = sa, Real.sin b = sb, Real.sin c = sc
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

end Minimal
#print axioms Minimal.Goes.three_from_both_sides
#print axioms Minimal.Goes.with_fewer_a_question_is_left
#print axioms Minimal.Goes.all_turned_nothing_tells
#print axioms Minimal.as_ours_numbered
#print axioms Minimal.as_much_at_every_place
#print axioms Minimal.round_after_round
#print axioms Minimal.in_one_order_too
