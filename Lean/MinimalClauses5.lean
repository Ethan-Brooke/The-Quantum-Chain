/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalClauses4

/-!
**The chain's K5, clause by clause, on the minimal page.** The names of the clauses are the chain's own.
The chain has `N` references of `L` times nothing. That is `N L²` times nothing here, one number.
-/

set_option autoImplicit false

open Matrix hiding vec
open Complex Filter Topology
open scoped ComplexOrder Kronecker

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self cut cut_near root size_nonneg size_zero sum_of_units)

variable [Movers] {k m n : ℕ}

/-! ## The chain's K5 -/

/-- the event `Z` on the two together is the event `E` done at the second member, run for run, the first let be -/
def Beside (k : ℕ) (E : Event n) (Z : Event (k * n)) : Prop := List.Forall₂ (List.Forall₂ (AtSecond k)) E Z

/-- **what an event does,** as a map -/
noncomputable def actMap (N : ℕ) (E : Event n) : Maps n where
  toFun := act N E
  map_add' X Y := by
    simp only [act, sweep, Matrix.mul_add, Matrix.add_mul]; rw [← smul_add, ← List.sum_map_add]
  map_smul' c X := by
    simp only [act, sweep, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    rw [show (E.map fun S => c • (mat S * X * (mat S)ᴴ)) = (E.map fun S => mat S * X * (mat S)ᴴ).map (c • ·) by simp [List.map_map, Function.comp_def], ← List.smul_sum, smul_comm]

/-- what an event does is a sum of conjugations, one for each branch -/
theorem conjugations (N : ℕ) (E : Event n) : ∃ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∀ X, act N E X = ∑ a, K a * X * (K a)ᴴ := by
  let c : ℂ := ((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ)
  have cc : c * star c = (N : ℂ)⁻¹ := by simp only [c, star_def, conj_ofReal]; rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  refine ⟨E.length, fun a => c • mat (E.get a), fun X => ?_⟩
  have s : (E.map fun S => mat S * X * (mat S)ᴴ).sum = ∑ a : Fin E.length, mat (E.get a) * X * (mat (E.get a))ᴴ := by
    conv_lhs => rw [← List.ofFn_get E, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [act, sweep, s, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cc]

/-- **the chain's K5,** clause by clause, for one event `E` against `N` times nothing -/
structure Clauses5 (n N : ℕ) (E : Event n) : Prop where
  /-- a member stands beside a reference of any size, every pair is made by the two members' own runs, and those go in either order -/
  beside_any : ∀ k : ℕ, (∃ z₀ : Reading (k * n), ∀ (x : Reading k) (y : Reading n), ∃ (u : Run k) (v : Run n) (U V : Run (k * n)), AtFirst n u U ∧ AtSecond k v V ∧ run U (run V z₀) = pair x y) ∧
    (∃ Z : Event (k * n), Beside k E Z) ∧ ∀ (u : Run k) (v : Run n) (U V : Run (k * n)), AtFirst n u U → AtSecond k v V → ∀ z : Reading (k * n), run U (run V z) = run V (run U z)
  /-- one family, beside a reference as large as the member, tells whether any map keeps what is positive positive beside every reference -/
  one_family_tells : 1 ≤ n → ∃ D : Fam (n * n), Live [D] ∧ ∀ Φ : Maps n, (besideMap n Φ (density [D])).PosSemidef ↔ Positive Φ
  /-- done beside a reference, the event does what it does alone, with the reference let be, and that settles it -/
  let_be : ∀ (k : ℕ) (Z : Event (k * n)), Beside k E Z → actMap N Z = besideMap k (actMap N E) ∧
    (∀ (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), act N Z (beside X Y) = beside X (act N E Y)) ∧
    (∀ Ψ : Maps (k * n), (∀ X Y, Ψ (beside X Y) = beside X (act N E Y)) → Ψ = actMap N Z) ∧
    (asks N E = 1 → ∀ (R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (X : Matrix (Fin k) (Fin k) ℂ), (act N Z R * beside X 1).trace = (R * beside X 1).trace)
  /-- every run of it, with any run after, is a trial that goes, with one unit for each output drawn, and never more than the whole -/
  bills : ∀ (k : ℕ) (Z : Event (k * n)), Beside k E Z → ∀ S ∈ Z, ∀ s ∈ S, ∀ (w : Run (k * n)) (P : Page (k * n)), P.book = ∅ → Goes (trial (s ++ w)) P ∧
    (left (trial (s ++ w)) P).book = marked (run w (run s P.reads)) ∧ ∀ w', (left (trial (s ++ w) ++ w') P).book.card ≤ 2 * (k * n)
  /-- it keeps what is positive positive beside every reference, and it is a sum of conjugations -/
  positive : (∀ (k : ℕ) (Z : Event (k * n)), Beside k E Z → ∀ R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ, R.PosSemidef → (act N Z R).PosSemidef) ∧ Positive (actMap N E) ∧
    ∃ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∀ X, act N E X = ∑ a, K a * X * (K a)ᴴ
  /-- what it returns is a trace -/
  returned_is : ∀ F : Fam n, num F ≠ 0 → share N E [F] = (act N E (density [F])).trace.re
  /-- where it returns no more than the reference on every family, it raises no trace, and returns no more beside any reference -/
  no_more : (∀ F : Fam n, num F ≠ 0 → share N E [F] ≤ 1) → (∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → (act N E R).trace.re ≤ R.trace.re) ∧
    ∀ (k : ℕ) (Z : Event (k * n)), Beside k E Z → ∀ F : Fam (k * n), num F ≠ 0 → share N Z [F] ≤ 1
  /-- it returns the whole on every family exactly when it keeps every trace, and then it does so beside any reference -/
  the_whole : ((∀ F : Fam n, num F ≠ 0 → share N E [F] = 1) ↔ ∀ R : Matrix (Fin n) (Fin n) ℂ, (act N E R).trace = R.trace) ∧
    ((∀ F : Fam n, num F ≠ 0 → share N E [F] = 1) → ∀ (k : ℕ) (Z : Event (k * n)), Beside k E Z → ∀ F : Fam (k * n), num F ≠ 0 → share N Z [F] = 1)

theorem beside_mats {E : Event n} {Z : Event (k * n)} (h : Beside k E Z) : Z.map mat = E.map fun S => beside 1 (mat S) := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, ih, beside_lists_second e]

theorem beside_list_sum (L : List (Matrix (Fin n) (Fin n) ℂ)) (X : Matrix (Fin k) (Fin k) ℂ) : (L.map (beside X)).sum = beside X L.sum := by
  induction L with
  | nil => simp [beside_zero_right]
  | cons M L ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, beside_add_right]

theorem beside_smul_right (c : ℂ) (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : beside X (c • Y) = c • beside X Y := by
  have := beside_smul 1 c X Y; simpa using this

theorem act_mats (N : ℕ) (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) : act N E X = (N : ℂ)⁻¹ • ((E.map mat).map fun M => M * X * Mᴴ).sum := by simp [act, sweep, List.map_map, Function.comp_def]
theorem asks_mats (N : ℕ) (E : Event n) : asks N E = (N : ℂ)⁻¹ • ((E.map mat).map fun M => Mᴴ * M).sum := by simp [asks, weigh, List.map_map, Function.comp_def]

theorem beside_act {E : Event n} {Z : Event (k * n)} (h : Beside k E Z) (N : ℕ) (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : act N Z (beside X Y) = beside X (act N E Y) := by
  rw [act_mats, beside_mats h, act_mats, beside_smul_right, ← beside_list_sum, List.map_map, List.map_map, List.map_map]
  congr 3; funext S; simp only [Function.comp]
  rw [beside_star, beside_mul, beside_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem beside_asks {E : Event n} {Z : Event (k * n)} (h : Beside k E Z) (N : ℕ) : asks N Z = beside 1 (asks N E) := by
  rw [asks_mats, beside_mats h, asks_mats, beside_smul_right, ← beside_list_sum, List.map_map, List.map_map, List.map_map]
  congr 3; funext S; simp only [Function.comp]
  rw [beside_star, beside_mul, conjTranspose_one, Matrix.one_mul]

theorem share_one (N : ℕ) (E : Event n) (F : Fam n) (hF : num F ≠ 0) : share N E [F] = stateOf F (asks N E) := share_single N E F hF
omit [Movers] in
theorem live_one {F : Fam n} : Live [F] ↔ num F ≠ 0 := by simp [Live, Simple.Live, num_is]
theorem trace_act (N : ℕ) (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) : (act N E X).trace = (X * asks N E).trace := by
  rw [act, asks, trace_smul, Matrix.mul_smul, trace_smul, trace_sweep]

theorem clauses5 (n N : ℕ) (E : Event n) : Clauses5 n N E := by
  have all_one : (∀ F : Fam n, num F ≠ 0 → share N E [F] = 1) → asks N E = 1 := fun h =>
    (clauses2 n).sure.2 _ (asks_pos N E).1 fun F hF => by rw [← share_one N E F hF]; exact h F hF
  have all_le : (∀ F : Fam n, num F ≠ 0 → share N E [F] ≤ 1) → (1 - asks N E).PosSemidef := fun h => by
    refine form_tells _ (by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, (asks_pos N E).1]) fun F => ?_
    by_cases hF : num F = 0
    · simp [hF]
    · have := h F hF; rw [share_one N E F hF, stateOf, div_le_one (size_pos hF)] at this
      rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_re]; linarith
  refine
    { beside_any := fun k => ⟨⟨pair full full, fun x y => ?_⟩, ?_, fun u v U V hU hV z => ?_⟩
      one_family_tells := one_family_tells
      let_be := fun k Z hZ => ?_
      bills := fun k Z _ S _ s _ w P hP => ?_
      positive := ⟨fun k Z _ R hR => act_pos N Z R hR, ?_, conjugations N E⟩
      returned_is := fun F hF => ?_
      no_more := fun h => ⟨fun R hR => ?_, fun k Z hZ F hF => ?_⟩
      the_whole := ⟨⟨fun h R => ?_, fun h F hF => ?_⟩, fun h k Z hZ F hF => ?_⟩ }
  · obtain ⟨u, hu⟩ := reached (full : Reading k) x; obtain ⟨v, hv⟩ := reached (full : Reading n) y
    obtain ⟨U, hU⟩ := first_is_there n u; obtain ⟨V, hV⟩ := second_is_there k v
    exact ⟨u, v, U, V, hU, hV, by rw [hV, hU, hu, hv]⟩
  · choose s hs using second_is_there (n := n) k
    refine ⟨E.map fun S => S.map s, ?_⟩
    have inner : ∀ S : Merged n, List.Forall₂ (AtSecond k) S (S.map s) := fun S => by
      induction S with
      | nil => exact List.Forall₂.nil
      | cons u S ih => exact List.Forall₂.cons (hs u) ih
    unfold Beside
    clear all_one all_le
    induction E with
    | nil => exact List.Forall₂.nil
    | cons S E ih => exact List.Forall₂.cons (inner S) ih
  · refine vec_injective ?_
    rw [vec_run, vec_run, vec_run, vec_run, mulVec_mulVec, mulVec_mulVec, (at_first_iff u U).mp hU, (at_second_iff v V).mp hV, beside_mul, beside_mul]; simp
  · have on_pairs := beside_act hZ N
    have uniq : ∀ Ψ : Maps (k * n), (∀ X Y, Ψ (beside X Y) = beside X (act N E Y)) → Ψ = actMap N Z := fun Ψ hΨ => settled_on_pairs Ψ (actMap N Z) fun X Y => (hΨ X Y).trans (on_pairs X Y).symm
    refine ⟨(uniq _ fun X Y => besideMap_beside _ X Y).symm, on_pairs, uniq, fun h1 R X => ?_⟩
    have : act N Z R * beside X 1 = act N Z (R * beside X 1) := by
      rw [act_mats, act_mats, beside_mats hZ, Matrix.smul_mul, List.map_map, List.map_map]; congr 1
      clear * -
      induction E with
      | nil => simp
      | cons S E ih =>
        rw [List.map_cons, List.sum_cons, Matrix.add_mul, ih, List.map_cons, List.sum_cons]; congr 1
        simp only [Function.comp]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]; congr 2
        rw [beside_star, beside_mul, beside_mul]; simp
    rw [this, trace_act, beside_asks hZ, h1, beside_one, Matrix.mul_one]
  · obtain ⟨a, b, -⟩ := trial_does (s ++ w) P hP
    exact ⟨a, by rw [b, run_append], fun w' => there_is_room _ P⟩
  · intro k R hR
    refine branches_positive (actMap N E) (fun i : Fin E.length => ((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ) • mat E[i]) (fun X => ?_) k R hR
    show act N E X = _
    have r : ((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ) * star ((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
      rw [star_def, conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have one : ∀ M : Matrix (Fin n) (Fin n) ℂ, (((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ) • M) * X * (((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ) • M)ᴴ = (N : ℂ)⁻¹ • (M * X * Mᴴ) := fun M => by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, r]
    simp only [one]
    rw [← Finset.smul_sum, act]; congr 1
    rw [sweep, ← List.sum_ofFn]; congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  · rw [trace_act]; exact share_is N E (live_one.mpr hF)
  · have := (all_le h)
    rw [trace_act]
    have nn : 0 ≤ (R * (1 - asks N E)).trace.re := by
      obtain ⟨X, hX⟩ := root R hR
      rw [← hX, Matrix.mul_assoc, trace_mul_comm]
      have := (this.mul_mul_conjTranspose_same X).trace_nonneg
      exact (Complex.le_def.mp this).1
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, sub_re] at nn; linarith
  · have h1 : ∀ F, Live F → share N E F ≤ 1 := ((k5 n).no_more N E).1.mpr (all_le h)
    exact (no_more_beside N N E Z (beside_asks hZ N)).1 h1 _ (live_one.mpr hF)
  · rw [trace_act, all_one h, Matrix.mul_one]
  · have : asks N E = 1 := by
      refine Matrix.ext fun a b => ?_
      have := h (single b a 1); rw [trace_act] at this
      rw [show (single b a (1 : ℂ) * asks N E).trace = asks N E a b by simp [Matrix.trace_single_mul]] at this
      rw [this, one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab]; exact trace_single_eq_of_ne b a 1 (Ne.symm hab)
    rw [share_one N E F hF, this, stateOf, one_mulVec, div_self (size_pos hF).ne']
  · rw [share_one N Z F hF, beside_asks hZ, all_one h, beside_one, stateOf, one_mulVec, div_self (size_pos hF).ne']

end Minimal.Stages
#print axioms Minimal.Stages.clauses5
