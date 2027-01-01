/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalThree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# In how many directions the least thing can go

One ring has nothing to ask. Two rings are the least thing with a question in it, a two-state system. Let two rings stand at each place, and let the thing hop one place along each axis in turn, forward for one answer and back for the other. Which answer is which may be another question of the two rings for each axis: `w a` is where the question of axis `a` points. Long waves of such a thing move as a Weyl spinor does, and there are three axes.

*What is assumed.* A thing that moves is two rings at a place, and which way it goes along an axis is a question of them. What is said of its speed and of its rest is a hypothesis of each theorem. None of this is derived here.

The file uses `MinimalThree`.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology

namespace Minimal

open Simple (Bits turn Step step steps z)
open Three (along along_adj beyond beyond_the_total)

/-! ## 1. A question as a yes and a no, and a hop -/

/-- the question that points along `u`, worth one for yes and less one for no -/
noncomputable def ask (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(u 0 : ℂ), u 1 - u 2 * I; u 1 + u 2 * I, -(u 0 : ℂ)]

theorem ask_is (u : Fin 3 → ℝ) : ask u = (2 : ℂ) • along u - 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ask, along] <;> ring
theorem ask_add (u v : Fin 3 → ℝ) : ask (u + v) = ask u + ask v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ask] <;> ring
theorem ask_smul (r : ℝ) (u : Fin 3 → ℝ) : ask (r • u) = (r : ℂ) • ask u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ask] <;> ring
theorem ask_zero : ask 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ask]
theorem ask_trace (u : Fin 3 → ℝ) : (ask u).trace = 0 := by simp [ask, trace_fin_two]

/-- two questions one after the other: how far they point the same way -/
theorem ask_twice (u v : Fin 3 → ℝ) : ask u * ask v + ask v * ask u = ((2 * (u ⬝ᵥ v) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [ask, dotProduct, Fin.sum_univ_three] <;> ring
theorem ask_pair (u v : Fin 3 → ℝ) : (ask u * ask v).trace = ((2 * (u ⬝ᵥ v) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [ask, trace_fin_two, dotProduct, Fin.sum_univ_three] <;> ring

/-- **a hop, on a wave.** Along one axis the wave gains `p` to a place. Forward on yes and back on no, for the question along `u` -/
noncomputable def hop (u : Fin 3 → ℝ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (Real.cos p : ℂ) • 1 - ((Real.sin p : ℂ) * I) • ask u

/-- it is the yes part carried forward and the no part carried back -/
theorem hop_is (u : Fin 3 → ℝ) (p : ℝ) : hop u p = Complex.exp (-(p * I)) • along u + Complex.exp (p * I) • (1 - along u) := by
  rw [hop, ask_is, ← neg_mul, exp_mul_I, exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-! ## 2. The hop is a mover of the page -/

/-- **where the question is which of the two rings, the hop is one mover.** To the first ring of a place it brings the first ring of the place behind, and to the second the second of the place ahead. `X` is a group of places, and `e` one step along the axis -/
def hopMover {X : Type*} [AddCommGroup X] (e : X) : Equiv.Perm (X × Fin 2) where
  toFun r := (if r.2 = 0 then r.1 - e else r.1 + e, r.2)
  invFun r := (if r.2 = 0 then r.1 + e else r.1 - e, r.2)
  left_inv r := by obtain ⟨x, i⟩ := r; fin_cases i <;> simp
  right_inv r := by obtain ⟨x, i⟩ := r; fin_cases i <;> simp

/-- on a wave it does what `hop` says -/
theorem the_mover_is_the_hop {X : Type*} [AddCommGroup X] (e : X) (p : ℝ) (φ : X → ℂ) (h1 : ∀ x, φ (x + e) = Complex.exp (p * I) * φ x) (h2 : ∀ x, φ (x - e) = Complex.exp (-(p * I)) * φ x) (v : Fin 2 → ℂ) (x : X) (i : Fin 2) :
    (fun r : X × Fin 2 => φ r.1 * v r.2) (hopMover e (x, i)) = φ x * (hop ![1, 0, 0] p *ᵥ v) i := by
  rw [hop_is]; fin_cases i
  · simp [hopMover, h2, along, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [hopMover, h1, along, mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- so it is a mover of a page whose rings are two to a place, and the page does it in one line -/
theorem on_the_page {X : Type*} [AddCommGroup X] {r : ℕ} (at_ : X × Fin 2 ≃ Fin r) (e : X) (x : Bits r) (s : X × Fin 2) :
    step (fun _ : Fin 1 => at_.permCongr (hopMover e)) (.inr 0) x (at_ s) = x (at_ (hopMover e s)) := by
  show x (at_.permCongr (hopMover e) (at_ s)) = _; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- **along any other question it is the same hop between two changes of the rings** -/
theorem hop_turned {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) {u u' : Fin 3 → ℝ} (h : Vᴴ * ask u * V = ask u') (p : ℝ) : Vᴴ * hop u p * V = hop u' p := by
  rw [hop, hop, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, Matrix.mul_smul, Matrix.smul_mul, h]

/-! ## 3. How fast a long wave goes -/

/-- hops one after another. Each is a question and how much the wave gains along its axis, on the scale `ε` -/
noncomputable def hops (L : List ((Fin 3 → ℝ) × ℝ)) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (L.map fun x => hop x.1 (ε * x.2)).prod

/-- the questions added up, each by what the wave gains along its axis -/
def added (L : List ((Fin 3 → ℝ) × ℝ)) : Fin 3 → ℝ := (L.map fun x => x.2 • x.1).sum

theorem sin_over (p : ℝ) : Tendsto (fun ε : ℝ => Real.sin (ε * p) / ε) (𝓝[≠] 0) (𝓝 p) := by
  have d : HasDerivAt (fun ε : ℝ => Real.sin (ε * p)) p 0 := by
    have := (Real.hasDerivAt_sin (0 * p)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const p)
    simpa [Function.comp_def] using this
  have := d.tendsto_slope
  refine this.congr fun ε => ?_
  simp [slope, div_eq_inv_mul]

theorem cos_over (p : ℝ) : Tendsto (fun ε : ℝ => (Real.cos (ε * p) - 1) / ε ^ 2) (𝓝[≠] 0) (𝓝 (-(p ^ 2 / 2))) := by
  have h := ((sin_over (p / 2)).pow 2).const_mul (-2)
  have e : (-2 : ℝ) * (p / 2) ^ 2 = -(p ^ 2 / 2) := by ring
  rw [e] at h
  refine h.congr fun ε => ?_
  have c : Real.cos (ε * p) = 1 - 2 * Real.sin (ε * (p / 2)) ^ 2 := by
    have := Real.cos_two_mul (ε * (p / 2)); have s := Real.sin_sq_add_cos_sq (ε * (p / 2))
    rw [show 2 * (ε * (p / 2)) = ε * p by ring] at this; linarith
  rw [c, div_pow]; ring

theorem both_limits (L : List ((Fin 3 → ℝ) × ℝ)) (unit : ∀ x ∈ L, x.1 ⬝ᵥ x.1 = 1) :
    Tendsto (fun ε : ℝ => ((ε : ℂ)⁻¹) • (hops L ε - 1)) (𝓝[≠] 0) (𝓝 (-(I • ask (added L)))) ∧
    Tendsto (fun ε : ℝ => ((ε : ℂ)⁻¹) ^ 2 * ((hops L ε).trace - 2)) (𝓝[≠] 0) (𝓝 (-((added L ⬝ᵥ added L : ℝ) : ℂ))) := by
  induction L with
  | nil =>
    have a : added [] = 0 := rfl
    refine ⟨?_, ?_⟩
    · simp only [hops, List.map_nil, List.prod_nil, sub_self, smul_zero, a, ask_zero, neg_zero]; exact tendsto_const_nhds
    · simp only [hops, List.map_nil, List.prod_nil, trace_one, Fintype.card_fin, a]; simp
  | cons x L ih =>
    obtain ⟨i1, i2⟩ := ih fun y hy => unit y (List.mem_cons_of_mem _ hy)
    have ux := unit x List.mem_cons_self
    obtain ⟨u, p⟩ := x
    have ad : added ((u, p) :: L) = p • u + added L := rfl
    have cs : ∀ ε, hops ((u, p) :: L) ε = hop u (ε * p) * hops L ε := fun ε => rfl
    have S : Tendsto (fun ε : ℝ => ((Real.sin (ε * p) / ε : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (p : ℂ)) := (continuous_ofReal.tendsto _).comp (sin_over p)
    have C2 : Tendsto (fun ε : ℝ => (((Real.cos (ε * p) - 1) / ε ^ 2 : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 ((-(p ^ 2 / 2) : ℝ) : ℂ)) := (continuous_ofReal.tendsto _).comp (cos_over p)
    have E : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
    have C0 : Tendsto (fun ε : ℝ => ((Real.cos (ε * p) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
      have : Tendsto (fun ε : ℝ => ((Real.cos (ε * p) : ℝ) : ℂ)) (𝓝 0) (𝓝 ((Real.cos (0 * p) : ℝ) : ℂ)) :=
        (continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const))).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := eventually_mem_nhdsWithin
    have W : Tendsto (fun ε : ℝ => hops L ε) (𝓝[≠] 0) (𝓝 1) := by
      have := (E.smul i1).add_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [zero_smul, zero_add] at this
      refine this.congr' (ne.mono fun ε h => ?_)
      rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.2 h), one_smul, sub_add_cancel]
    refine ⟨?_, ?_⟩
    · -- the first order
      have t := (((E.mul C2).smul W).sub ((S.mul_const I).smul ((tendsto_const_nhds (x := ask u)).mul W))).add i1
      have g : ((0 : ℂ) * ((-(p ^ 2 / 2) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((p : ℂ) * I) • (ask u * 1) + -(I • ask (added L)) = -(I • ask (added ((u, p) :: L))) := by
        rw [ad, ask_add, ask_smul, zero_mul, zero_smul, Matrix.mul_one, smul_add, smul_smul, mul_comm I (p : ℂ)]; abel
      rw [g] at t
      refine t.congr' (ne.mono fun ε h => ?_)
      have hc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 h
      show _ = ((ε : ℂ)⁻¹) • (hops ((u, p) :: L) ε - 1)
      rw [cs, hop, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ofReal_div, ofReal_sub, ofReal_one, ofReal_pow]
      field_simp; ring
    · -- the second
      have tr : Tendsto (fun ε : ℝ => (ask u * (((ε : ℂ)⁻¹) • (hops L ε - 1))).trace) (𝓝[≠] 0) (𝓝 ((ask u * -(I • ask (added L))).trace)) :=
        ((continuous_id.matrix_trace).tendsto _).comp ((tendsto_const_nhds (x := ask u)).mul i1)
      have t := ((C0.mul i2).add (C2.const_mul 2)).sub ((S.mul_const I).mul tr)
      have g : (1 : ℂ) * -((added L ⬝ᵥ added L : ℝ) : ℂ) + 2 * ((-(p ^ 2 / 2) : ℝ) : ℂ) - (p : ℂ) * I * (ask u * -(I • ask (added L))).trace = -((added ((u, p) :: L) ⬝ᵥ added ((u, p) :: L) : ℝ) : ℂ) := by
        have dd : (p • u + added L) ⬝ᵥ (p • u + added L) = p ^ 2 + 2 * p * (u ⬝ᵥ added L) + added L ⬝ᵥ added L := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, ux, dotProduct_comm (added L) u]; simp only [smul_eq_mul]; ring
        rw [Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul, ask_pair, ad, dd]
        push_cast; simp only [smul_eq_mul]
        linear_combination (2 * (p : ℂ) * ((u ⬝ᵥ added L : ℝ) : ℂ)) * I_mul_I
      rw [g] at t
      refine t.congr' (ne.mono fun ε h => ?_)
      have hc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 h
      show _ = ((ε : ℂ)⁻¹) ^ 2 * ((hops ((u, p) :: L) ε).trace - 2)
      rw [cs, hop, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, trace_smul, Matrix.mul_smul, trace_smul, Matrix.mul_sub, Matrix.mul_one, trace_sub, ask_trace]
      simp only [smul_eq_mul, ofReal_div, ofReal_sub, ofReal_one, ofReal_pow]
      field_simp; ring

/-- **1. How fast a long wave goes.** Hops one after another turn a wave by an angle whose cosine, twice over, is the trace. For long waves the square of that angle is the length, squared, of the questions added up -/
theorem how_fast (L : List ((Fin 3 → ℝ) × ℝ)) (unit : ∀ x ∈ L, x.1 ⬝ᵥ x.1 = 1) :
    Tendsto (fun ε : ℝ => (2 - (hops L ε).trace.re) / ε ^ 2) (𝓝[≠] 0) (𝓝 (added L ⬝ᵥ added L)) := by
  have t := (continuous_re.tendsto _).comp (both_limits L unit).2
  have t := t.neg
  rw [neg_re, ofReal_re, neg_neg] at t
  refine t.congr fun ε => ?_
  show -(((ε : ℂ)⁻¹) ^ 2 * ((hops L ε).trace - 2)).re = _
  rw [show ((ε : ℂ)⁻¹) ^ 2 = (((ε⁻¹) ^ 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, sub_re, show ((2 : ℂ)).re = 2 from rfl]
  rw [div_eq_mul_inv, inv_pow]; ring

/-! ## 4. How many axes -/

variable {d : ℕ} (w : Fin d → Fin 3 → ℝ)

/-- for a wave that gains `p a` along each axis: the questions added up. Its length is how fast the wave goes -/
def drift (p : Fin d → ℝ) : Fin 3 → ℝ := ∑ a, p a • w a

theorem drift_is (p : Fin d → ℝ) : drift w p = added (List.ofFn fun a => (w a, p a)) := by
  rw [added, List.map_ofFn, List.sum_ofFn]; rfl

def driftMap : (Fin d → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := drift w
  map_add' p q := by simp [drift, add_smul, Finset.sum_add_distrib]
  map_smul' r p := by simp [drift, mul_smul, Finset.smul_sum]

/-- **2. Four axes are too many.** With more than three there is a direction in which the thing does not go at all, whichever questions are taken -/
theorem four_are_too_many (h : 3 < d) : ∃ p : Fin d → ℝ, p ≠ 0 ∧ drift w p = 0 := by
  by_contra c; push Not at c
  have inj : Function.Injective (driftMap w) := (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun n => c p n hp
  have := LinearMap.finrank_le_finrank_of_injective inj
  simp at this; omega

/-- **one speed:** it goes as fast in every direction -/
def OneSpeed : Prop := ∃ c : ℝ, 0 < c ∧ ∀ p : Fin d → ℝ, drift w p ⬝ᵥ drift w p = c * (p ⬝ᵥ p)

theorem drift_dot (p r : Fin d → ℝ) : drift w p ⬝ᵥ drift w r = ∑ a, ∑ b, p a * r b * (w a ⬝ᵥ w b) := by
  rw [drift, sum_dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [drift, dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem drift_one (a : Fin d) : drift w (Pi.single a 1) = w a := by
  classical
  rw [drift, Finset.sum_eq_single a (fun b _ h => by simp [h]) (by simp)]; simp

/-- **3. One speed says that the questions of any two axes are square to one another:** to be sure of the one is to know nothing of the other -/
theorem one_speed_iff (unit : ∀ a, w a ⬝ᵥ w a = 1) : OneSpeed w ↔ ∀ a b, a ≠ b → w a ⬝ᵥ w b = 0 := by
  classical
  constructor
  · rintro ⟨c, hc, h⟩ a b ab
    have c1 : c = 1 := by
      have := h (Pi.single a 1); rw [drift_one, unit] at this; simpa using this.symm
    have s := h (Pi.single a 1 + Pi.single b 1)
    have l : drift w (Pi.single a 1 + Pi.single b 1) = w a + w b := by
      have := (driftMap w).map_add (Pi.single a 1) (Pi.single b 1)
      change drift w _ = drift w _ + drift w _ at this
      rw [this, drift_one, drift_one]
    rw [l, add_dotProduct, dotProduct_add, dotProduct_add, unit, unit, dotProduct_comm (w b), c1, add_dotProduct, dotProduct_add, dotProduct_add] at s
    simp [ab, ab.symm] at s; linarith
  · intro h
    refine ⟨1, one_pos, fun p => ?_⟩
    rw [drift_dot, one_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [h a b hb.symm, mul_zero]) (by simp), unit, mul_one]

/-- **4. So at one speed there are three axes at most** -/
theorem at_one_speed_three_at_most (h : OneSpeed w) : d ≤ 3 := by
  by_contra c
  obtain ⟨p, p0, e⟩ := four_are_too_many w (by omega)
  obtain ⟨k, hk, s⟩ := h
  have := s p; rw [e, zero_dotProduct] at this
  have z := (mul_eq_zero.1 this.symm).resolve_left hk.ne'
  exact p0 (dotProduct_self_eq_zero.1 z)

/-- **it has no rest:** whatever turn is made at every place at each step, there is a wave that it leaves standing. So no such turn sets a least rate -/
def NoRest : Prop := ∀ r : Fin 3 → ℝ, ∃ p : Fin d → ℝ, drift w p + r = 0

/-- **5. With fewer than three axes there is room for a rest:** a turn at the places that no wave can undo, so that every wave goes at that rate or more -/
theorem with_fewer_it_can_rest (h : d < 3) : ∃ r : Fin 3 → ℝ, r ≠ 0 ∧ ∀ p : Fin d → ℝ, r ⬝ᵥ r ≤ (drift w p + r) ⬝ᵥ (drift w p + r) := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin d → ℝ) := { toFun := fun r a => w a ⬝ᵥ r, map_add' := fun r s => by funext a; exact dotProduct_add _ _ _, map_smul' := fun c r => by funext a; simp }
  have : ∃ r, r ≠ 0 ∧ f r = 0 := by
    by_contra c; push Not at c
    have inj : Function.Injective f := (injective_iff_map_eq_zero _).2 fun r hr => by_contra fun n => c r n hr
    have := LinearMap.finrank_le_finrank_of_injective inj
    simp at this; omega
  obtain ⟨r, r0, hr⟩ := this
  refine ⟨r, r0, fun p => ?_⟩
  have sq : drift w p ⬝ᵥ r = 0 := by
    rw [drift, sum_dotProduct]; refine Finset.sum_eq_zero fun a _ => ?_
    rw [smul_dotProduct, show w a ⬝ᵥ r = 0 from congrFun hr a, smul_zero]
  have nn : 0 ≤ drift w p ⬝ᵥ drift w p := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [add_dotProduct, dotProduct_add, dotProduct_add, sq, dotProduct_comm r (drift w p), sq]; linarith

/-- **6. Three, and just three.** Let the thing go at one speed in every direction. Then it has no rest exactly when there are three axes -/
theorem three_and_just_three (h : OneSpeed w) : NoRest w ↔ d = 3 := by
  have le := at_one_speed_three_at_most w h
  constructor
  · intro n
    by_contra c
    obtain ⟨r, r0, hr⟩ := with_fewer_it_can_rest w (by omega)
    obtain ⟨p, hp⟩ := n r
    have := hr p; rw [hp, zero_dotProduct] at this
    have nn : 0 ≤ r ⬝ᵥ r := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact r0 (dotProduct_self_eq_zero.1 (le_antisymm this nn))
  · rintro rfl r
    obtain ⟨k, hk, s⟩ := h
    have inj : Function.Injective (driftMap w) := (injective_iff_map_eq_zero _).2 fun p hp => by
      have := s p; rw [show drift w p = 0 from hp, zero_dotProduct] at this
      exact dotProduct_self_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hk.ne')
    obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective inj (-r)
    exact ⟨p, by rw [show drift w p = -r from hp, neg_add_cancel]⟩

/-- **it can go in every direction:** there is no direction in which a long wave stands -/
def Goes : Prop := ∀ p : Fin d → ℝ, p ≠ 0 → drift w p ≠ 0

/-- to have no rest is the same as this: **there is nothing to ask of it but which way it goes.** Every question of the two rings is a direction -/
theorem no_rest_iff : NoRest w ↔ ∀ r : Fin 3 → ℝ, ∃ p : Fin d → ℝ, drift w p = r :=
  ⟨fun h r => (h (-r)).imp fun p hp => by rwa [← sub_eq_add_neg, sub_eq_zero] at hp, fun h r => (h (-r)).imp fun p hp => by rw [hp, neg_add_cancel]⟩

/-- **7. Three from two sentences.** It can go in every direction. There is nothing to ask of it but which way it goes. Then there are three axes, no more and no fewer. Nothing is asked of its speed -/
theorem three_from_two_sentences (goes : Goes w) (else_ : NoRest w) : d = 3 := by
  have inj : Function.Injective (driftMap w) := (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun n => goes p n hp
  have sur : Function.Surjective (driftMap w) := (no_rest_iff w).1 else_
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := LinearMap.finrank_le_finrank_of_surjective sur
  simp at a b; omega

/-- **8. And three can be had:** the three questions of two rings, one to an axis -/
theorem three_can_be_had : (∀ a : Fin 3, (Pi.single a 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single a 1 = 1) ∧ OneSpeed (fun a : Fin 3 => (Pi.single a 1 : Fin 3 → ℝ)) ∧ NoRest fun a : Fin 3 => (Pi.single a 1 : Fin 3 → ℝ) := by
  have u : ∀ a : Fin 3, (Pi.single a 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := fun a => by simp
  have o : OneSpeed fun a : Fin 3 => (Pi.single a 1 : Fin 3 → ℝ) := (one_speed_iff _ u).2 fun a b h => by simp [h]
  exact ⟨u, o, (three_and_just_three _ o).2 rfl⟩

/-- **9. Each sentence is needed.** Two axes meet the first and not the second. Four meet the second and not the first -/
theorem each_sentence_is_needed : (Goes ![(![1, 0, 0] : Fin 3 → ℝ), ![0, 1, 0]] ∧ ¬ NoRest ![(![1, 0, 0] : Fin 3 → ℝ), ![0, 1, 0]]) ∧
    (NoRest ![(![1, 0, 0] : Fin 3 → ℝ), ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] ∧ ¬ Goes ![(![1, 0, 0] : Fin 3 → ℝ), ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]) := by
  refine ⟨⟨fun p p0 e => p0 ?_, fun h => ?_⟩, fun r => ⟨![-(r 0), -(r 1), -(r 2), 0], ?_⟩, fun h => h ![0, 0, 1, -1] ?_ ?_⟩
  · have e0 := congrFun e 0; have e1 := congrFun e 1
    simp [drift, Fin.sum_univ_two] at e0 e1
    funext i; fin_cases i; exacts [e0, e1]
  · obtain ⟨p, hp⟩ := h ![0, 0, 1]
    have := congrFun hp 2; simp [drift, Fin.sum_univ_two] at this
  · funext i; fin_cases i <;> simp [drift, Fin.sum_univ_four]
  · intro e; have := congrFun e 2; simp at this
  · funext i; fin_cases i <;> simp [drift, Fin.sum_univ_four]

/-! ## 5. The least thing -/

/-- one ring by itself has nothing to ask beyond the total -/
theorem one_ring_has_nothing_to_ask {m : ℕ} {σ : Fin m → Equiv.Perm (Fin 1)} (h : Simple.Joined σ) : Module.finrank ℝ (beyond σ) = 0 := by
  have := beyond_the_total h le_rfl; omega

/-- five questions of four rings, in whole Gaussian numbers -/
def five : Fin 5 → Matrix (Fin 4) (Fin 4) GaussianInt := ![
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
  !![0, 0, ⟨0, -1⟩, 0; 0, 0, 0, ⟨0, -1⟩; ⟨0, 1⟩, 0, 0, 0; 0, ⟨0, 1⟩, 0, 0],
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1],
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0],
  !![0, ⟨0, -1⟩, 0, 0; ⟨0, 1⟩, 0, 0, 0; 0, 0, 0, ⟨0, 1⟩; 0, 0, ⟨0, -1⟩, 0]]

/-- **10. It has to be the least thing.** Four rings have five questions, any two of them square to one another. So a larger thing has room for more -/
theorem four_rings_have_five : ∀ a b, five a * five b + five b * five a = if a = b then 2 else 0 := by decide +kernel

end Minimal
#print axioms Minimal.the_mover_is_the_hop
#print axioms Minimal.on_the_page
#print axioms Minimal.hop_turned
#print axioms Minimal.both_limits
#print axioms Minimal.how_fast
#print axioms Minimal.four_are_too_many
#print axioms Minimal.one_speed_iff
#print axioms Minimal.at_one_speed_three_at_most
#print axioms Minimal.with_fewer_it_can_rest
#print axioms Minimal.three_and_just_three
#print axioms Minimal.no_rest_iff
#print axioms Minimal.three_from_two_sentences
#print axioms Minimal.three_can_be_had
#print axioms Minimal.each_sentence_is_needed
#print axioms Minimal.one_ring_has_nothing_to_ask
#print axioms Minimal.four_rings_have_five
