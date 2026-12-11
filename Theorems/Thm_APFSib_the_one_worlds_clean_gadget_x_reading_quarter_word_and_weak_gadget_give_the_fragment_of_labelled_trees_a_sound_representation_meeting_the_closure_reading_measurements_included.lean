/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, piece M4, 2026-11-29; not gated, not reviewed)
name: APFSib_the_one_worlds_clean_gadget_x_reading_quarter_word_and_weak_gadget_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_closure_reading_measurements_included
title: At every situation, whichever way carries, the one world's clean gadget, its x-reading, its quarter word and its
 weak gadget give the fragment of labelled trees of them a sound representation of rank two meeting the closure
 reading: effects, states, and measurements of every number of outcomes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 21:05 Pacific: "Yes", to this seat's offer to match passes 301 and 302
 and then do M4. Sib's coordination NOTE (15:55), piece M4. The builder's row 160 (the clean gadget, x-reading and
 quarter word on the labelled trees, whose sem and shape proofs this one follows step for step). Sib's M0 (the
 labelled trees and their representation), M1 (labelled trees of the four shapes approach a family meeting the tuple
 laws and the weak law) and the weak gadget (worldWeak, worldWeak_eq, worldWeak_shape, weakCoin_fit, wTotal_pos). The
 builder's pass 302, row 167 (the tuple laws and a weak reading of strength a third to two thirds other than a half
 hold every POVM at every situation), which rests on Sib's M2.
status: PROVED, from the files named; no hypothesis.
statement: in words.
 1. (sandwich_scale) A turn D(r) acts on every matrix as a scale times D(θ) followed by a diagonal map, when the scale
    times the first entry's square is one and the scale times both entries times θ is r.
 2. (weak_of_ratio_turns) An instrument each of whose branches is a weight times a turn D(r), with r of squared size
    two or a half, is a weak reading of strength a third along the third axis: new weights, unit turns, and on each
    side of the reading weights summing to one.
 3. (the_fragment_of_labelled_trees_of_the_four_shapes_has_a_sound_representation_meeting_the_closure_reading) For
    instruments of the four shapes, a turn that never comes back, a reading along the second axis, a balanced quarter
    turn and a weak reading of strength a third, the fragment of labelled trees at a situation has a sound
    representation of rank two meeting all three parts of the closure reading. The measurement part: for every k and
    every POVM of k positive contractions summing to one, and every ε above nought, some labelled tree with k outcomes
    has, outcome by outcome, effects nearer than ε in both parts of every entry.
 4. (ratio_two_or_half, world_weak_has_the_weak_shape) At every situation the world's weak gadget is a weak reading of
    strength a third along the third axis.
 5. (the_one_worlds_four_instruments_give_the_labelled_trees_a_sound_representation_meeting_the_closure_reading) There
    are instruments at every situation whose operators and next situations are exactly the world's clean gadget, its
    x-reading, its quarter word and its weak gadget; and at every situation s0 the fragment whose measurements are the
    labelled trees of them has a sound representation of rank two meeting KSaturationClosure.
note: This is row 160 with the weak gadget added and the measurement part now met. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFOne_at_every_situation_the_one_worlds_clean_gadget_x_reading_and_quarter_word_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_effect_and_state_parts
import Theorems.Thm_APFSib_at_every_situation_the_one_worlds_weak_gadget_with_the_partner_held_raw_in_a_coin_of_weights_one_to_two_sums_to_one_and_reads_the_carriers_sides_a_third_to_two_thirds
import Theorems.Thm_APFSib_labelled_trees_of_instruments_of_the_four_shapes_meet_the_tuple_laws_and_a_weak_law_and_the_tuples_a_family_comes_near_meet_the_laws_with_closure_and_keep_its_weak_law
import Theorems.Thm_APFOne_the_tuple_laws_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_hold_every_POVM_at_every_situation

set_option autoImplicit false

open Matrix APFSib.Steering ComplexConjugate

namespace APFSib.WorldClosure

open APFSib.Tuple APFSib.Fragment APFSib.Measure

/-- A turn D(r) is a scale times D(θ) followed by a diagonal map, when the scale's square times the first entry's square
is one and the product carries the turn. -/
theorem sandwich_scale (a d c : ℝ) (θ r : ℂ) (hθ : ‖θ‖ = 1) (h1 : c * a ^ 2 = 1)
    (h2 : ((c * a * d : ℝ) : ℂ) * θ = r) (F : M2) :
    (D r)ᴴ * F * D r = ((c : ℝ) : ℂ) •
      ((D θ * !![((a : ℝ) : ℂ), 0; 0, ((d : ℝ) : ℂ)])ᴴ * F * (D θ * !![((a : ℝ) : ℂ), 0; 0, ((d : ℝ) : ℂ)])) := by
  have hθθ : conj θ * θ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; norm_num
  have hc1 : ((c : ℝ) : ℂ) * (((a : ℝ) : ℂ) * ((a : ℝ) : ℂ)) = 1 := by
    have : ((c : ℝ) : ℂ) * ((a : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast h1
    rw [← this]; ring
  subst h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_ofReal] <;>
    first
      | ring1
      | linear_combination (-(F 0 0)) * hc1
      | linear_combination (((c : ℝ) : ℂ) * ((d : ℝ) : ℂ) * ((d : ℝ) : ℂ) * conj θ * θ * F 1 1) * hc1

/-- An instrument each of whose branches is a weight times a turn D(r), with r of squared size two or a half, is a weak
reading of strength a third along the third axis, with new weights and unit turns. -/
theorem weak_of_ratio_turns {n : ℕ} (K : Fin n → M2) (hsum : ∑ j, (K j)ᴴ * K j = 1) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (r : Fin n → ℂ) (hr : ∀ j, Complex.normSq (r j) = 2 ∨ Complex.normSq (r j) = 1 / 2)
    (hK : ∀ j F, (K j)ᴴ * F * K j = ((w j : ℝ) : ℂ) • ((D (r j))ᴴ * F * D (r j))) :
    ∃ (w' : Fin n → ℝ) (θ : Fin n → ℂ) (b : Fin n → Bool), (∀ j, 0 ≤ w' j) ∧ (∀ j, ‖θ j‖ = 1) ∧
      ∑ j, (if b j then w' j else 0) = 1 ∧ ∑ j, (if b j then 0 else w' j) = 1 ∧
      ∀ j F, (K j)ᴴ * F * K j =
        ((w' j : ℝ) : ℂ) • ((D (θ j) * wk (1 / 3) (b j))ᴴ * F * (D (θ j) * wk (1 / 3) (b j))) := by
  have hrne : ∀ j, ‖r j‖ ≠ 0 := by
    intro j h
    have := hr j
    rw [Complex.normSq_eq_norm_sq, h] at this
    norm_num at this
  have hnorm : ∀ j, ‖r j‖ ^ 2 = Complex.normSq (r j) := fun j => (Complex.normSq_eq_norm_sq _).symm
  set b : Fin n → Bool := fun j => decide (Complex.normSq (r j) = 2) with hbdef
  set θ : Fin n → ℂ := fun j => r j / ((‖r j‖ : ℝ) : ℂ) with hθdef
  have hθ : ∀ j, ‖θ j‖ = 1 := by
    intro j
    simp only [hθdef]
    rw [norm_div, Complex.norm_real, norm_norm, div_self (hrne j)]
  have hcarry : ∀ j (X : ℝ), X = ‖r j‖ → ((X : ℝ) : ℂ) * θ j = r j := by
    intro j X hX
    have hc : ((‖r j‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrne j
    simp only [hθdef, hX]
    field_simp
  have h13 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt (1 - 1 / 3) ^ 2 = 1 - 1 / 3 := Real.sq_sqrt (by norm_num)
  have hconv : ∀ j F, (D (r j))ᴴ * F * D (r j) = ((if b j then (3 : ℝ) else 3 / 2 : ℝ) : ℂ) •
      ((D (θ j) * wk (1 / 3) (b j))ᴴ * F * (D (θ j) * wk (1 / 3) (b j))) := by
    intro j F
    by_cases hb : Complex.normSq (r j) = 2
    · have hbj : b j = true := by simp [hbdef, hb]
      rw [hbj, if_pos rfl]
      have hX : 3 * Real.sqrt (1 / 3) * Real.sqrt (1 - 1 / 3) = ‖r j‖ := by
        have h0 : 0 ≤ 3 * Real.sqrt (1 / 3) * Real.sqrt (1 - 1 / 3) := by positivity
        have hsq : (3 * Real.sqrt (1 / 3) * Real.sqrt (1 - 1 / 3)) ^ 2 = ‖r j‖ ^ 2 := by
          rw [hnorm, hb, mul_pow, mul_pow, h13, h23]; norm_num
        exact (sq_eq_sq₀ h0 (norm_nonneg _)).mp hsq
      have := sandwich_scale (Real.sqrt (1 / 3)) (Real.sqrt (1 - 1 / 3)) 3 (θ j) (r j) (hθ j)
        (by rw [h13]; norm_num) (hcarry j _ hX) F
      simpa [wk] using this
    · have hb' : Complex.normSq (r j) = 1 / 2 := (hr j).resolve_left hb
      have hbj : b j = false := by simp [hbdef, hb]
      rw [hbj, if_neg (by simp)]
      have hX : 3 / 2 * Real.sqrt (1 - 1 / 3) * Real.sqrt (1 / 3) = ‖r j‖ := by
        have h0 : 0 ≤ 3 / 2 * Real.sqrt (1 - 1 / 3) * Real.sqrt (1 / 3) := by positivity
        have hsq : (3 / 2 * Real.sqrt (1 - 1 / 3) * Real.sqrt (1 / 3)) ^ 2 = ‖r j‖ ^ 2 := by
          rw [hnorm, hb', mul_pow, mul_pow, h13, h23]; norm_num
        exact (sq_eq_sq₀ h0 (norm_nonneg _)).mp hsq
      have := sandwich_scale (Real.sqrt (1 - 1 / 3)) (Real.sqrt (1 / 3)) (3 / 2) (θ j) (r j) (hθ j)
        (by rw [h23]; norm_num) (hcarry j _ hX) F
      simpa [wk] using this
  -- the two sums of weights
  have hF1 : ∀ j, (K j)ᴴ * K j = ((w j : ℝ) : ℂ) • ((D (r j))ᴴ * D (r j)) := by
    intro j; have := hK j 1; rwa [Matrix.mul_one, Matrix.mul_one] at this
  have hDD00 : ∀ j, ((D (r j))ᴴ * D (r j)) 0 0 = 1 := by
    intro j; simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hDD11 : ∀ j, ((D (r j))ᴴ * D (r j)) 1 1 = ((Complex.normSq (r j) : ℝ) : ℂ) := by
    intro j
    simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    rw [mul_comm, Complex.mul_conj]
  have e00 : ∑ j, ((w j : ℝ) : ℂ) = 1 := by
    have h := congrFun (congrFun hsum 0) 0
    rw [Matrix.sum_apply] at h
    simp only [hF1, Matrix.smul_apply, hDD00, smul_eq_mul, mul_one, Matrix.one_apply_eq] at h
    exact h
  have e11 : ∑ j, ((w j * Complex.normSq (r j) : ℝ) : ℂ) = 1 := by
    have h := congrFun (congrFun hsum 1) 1
    rw [Matrix.sum_apply] at h
    simp only [hF1, Matrix.smul_apply, hDD11, smul_eq_mul, Matrix.one_apply_eq] at h
    rw [← h]; push_cast; rfl
  have hw1 : ∑ j, w j = 1 := by exact_mod_cast e00
  have hw2 : ∑ j, w j * Complex.normSq (r j) = 1 := by exact_mod_cast e11
  have hXY : ∑ j, (if b j then w j else 0) + ∑ j, (if b j then 0 else w j) = 1 := by
    have per : ∀ j, (if b j then w j else 0) + (if b j then 0 else w j) = w j := by
      intro j; split_ifs <;> ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => per j), hw1]
  have h2XY : 2 * ∑ j, (if b j then w j else 0) + 1 / 2 * ∑ j, (if b j then 0 else w j) = 1 := by
    have per : ∀ j, 2 * (if b j then w j else 0) + 1 / 2 * (if b j then 0 else w j) =
        w j * Complex.normSq (r j) := by
      intro j
      by_cases hb : Complex.normSq (r j) = 2
      · have hbj : b j = true := by simp [hbdef, hb]
        rw [hbj, if_pos rfl, if_pos rfl, hb]; ring
      · have hbj : b j = false := by simp [hbdef, hb]
        rw [hbj, if_neg (by simp), if_neg (by simp), (hr j).resolve_left hb]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => per j), hw2]
  refine ⟨fun j => if b j then 3 * w j else 3 / 2 * w j, θ, b, fun j => ?_, hθ, ?_, ?_, fun j F => ?_⟩
  · show 0 ≤ (if b j then 3 * w j else 3 / 2 * w j)
    split_ifs <;> nlinarith [hw j]
  · have e : ∀ j, (if b j then (if b j then 3 * w j else 3 / 2 * w j) else 0) = 3 * (if b j then w j else 0) := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum]
    linarith
  · have e : ∀ j, (if b j then 0 else (if b j then 3 * w j else 3 / 2 * w j)) = 3 / 2 * (if b j then 0 else w j) := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum]
    linarith
  · rw [hK, hconv, smul_smul]
    congr 1
    show ((w j : ℝ) : ℂ) * ((if b j then (3 : ℝ) else 3 / 2 : ℝ) : ℂ) =
      (((if b j then 3 * w j else 3 / 2 * w j) : ℝ) : ℂ)
    by_cases hbj : b j = true
    · rw [if_pos hbj, if_pos hbj]; push_cast; ring
    · rw [if_neg hbj, if_neg hbj]; push_cast; ring

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-- For instruments of the four shapes, a turn that never comes back, a reading along the second axis, a balanced quarter
turn and a weak reading of strength a third along the third axis, the fragment of labelled trees at a situation has a
sound representation of rank two meeting the closure reading: effects, states and measurements of every number of
outcomes. -/
theorem the_fragment_of_labelled_trees_of_the_four_shapes_has_a_sound_representation_meeting_the_closure_reading
    (q : ℝ) (hq : 0 < q)
    (hT : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (u : Fin (sem s a).n → ℂ) (j0 : Fin (sem s a).n),
      (∀ j, (sem s a).next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j = ((w j : ℝ) : ℂ) • ((D (u j))ᴴ * F * D (u j)))
    (hR : ∀ s, ∃ (a : A s) (v : ℂ) (wR : Fin (sem s a).n → ℝ) (pos : Fin (sem s a).n → Bool)
      (x : Fin (sem s a).n → (Fin 2 → ℂ)),
      ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
      ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
      ∀ j F, PCf F → ((sem s a).K j)ᴴ * F * (sem s a).K j =
        ((wR j * (form F (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v))
    (hQ : ∀ s, ∃ (a : A s) (m m' : ℕ) (e : Fin (sem s a).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, (Wm i)ᴴ * Wm i = 1) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inl i)))ᴴ * F * (sem s a).K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α i) * Q * D (β i))ᴴ * F * (D (α i) * Q * D (β i)))) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inr i)))ᴴ * F * (sem s a).K (e.symm (Sum.inr i)) =
        ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i)))
    (hW : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (θ : Fin (sem s a).n → ℂ) (b : Fin (sem s a).n → Bool),
      (∀ j, 0 ≤ w j) ∧ (∀ j, ‖θ j‖ = 1) ∧
      ∑ j, (if b j then w j else 0) = 1 ∧ ∑ j, (if b j then 0 else w j) = 1 ∧
      ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j =
        ((w j : ℝ) : ℂ) • ((D (θ j) * wk (1 / 3) (b j))ᴴ * F * (D (θ j) * wk (1 / 3) (b j))))
    (s0 : S) :
    ∃ R : APFTarget.SoundRep (ltreeFragment A sem s0), R.n = 2 ∧ APFTarget.KSaturationClosure R := by
  refine ⟨{ n := 2
            ρ := APFBridge.rhoOf
            e := eff
            effects_pos := fun t => APFSib.Join.posContraction_eff t
            states_density := APFBridge.states_density
            meas_sum := fun m => eff_yesAt_sum m.2
            weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t }, rfl, ?_, ?_, ?_⟩
  · intro E hE ε hε
    exact every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary q hq hT hR hQ E hE s0 ε hε
  · intro ρ hρ ε hε
    exact APFSib.StatePart.every_density_is_approached_by_the_matrix_of_a_mixture ρ hρ ε hε
  · intro k Es hEs hsum ε hε
    obtain ⟨⟨L⟩, hWk⟩ := labelled_trees_approach_a_family_meeting_the_tuple_laws_and_the_weak_law k q hq (1 / 3)
      (by norm_num) (by norm_num) hT hR hQ hW
    have hmem := APFOne.Core.tuple_laws_and_a_weak_reading_hold_every_POVM L (1 / 3) le_rfl (by norm_num)
      (by norm_num) hWk s0 Es (fun o => PCf_of_posContraction (Es o) (hEs o)) hsum
    obtain ⟨G, ⟨t, rfl⟩, hG⟩ := hmem (ε / 3) (by linarith)
    refine ⟨⟨k, t⟩, Equiv.refl _, fun o i j => ?_⟩
    have hij := small_entries (hG o) i j
    rw [Matrix.sub_apply] at hij
    exact ⟨lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans hij) (by linarith),
      lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans hij) (by linarith)⟩

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.WeakGadget
  APFBridge APFSib.Tuple

/-- If one of two nonzero reals is twice the other, each over the other is two or a half. -/
theorem ratio_two_or_half (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (h : a = 2 * b ∨ 2 * a = b) :
    (b / a = 2 ∨ b / a = 1 / 2) ∧ (a / b = 2 ∨ a / b = 1 / 2) := by
  rcases h with h | h
  · refine ⟨Or.inr ?_, Or.inl ?_⟩ <;> field_simp <;> linarith
  · refine ⟨Or.inl ?_, Or.inr ?_⟩ <;> field_simp <;> linarith

/-- At every situation, the one world's weak gadget is a weak reading of strength a third along the third axis. -/
theorem world_weak_has_the_weak_shape (s : Sit) :
    ∃ (w' : Fin 4 → ℝ) (θ : Fin 4 → ℂ) (b : Fin 4 → Bool), (∀ j, 0 ≤ w' j) ∧ (∀ j, ‖θ j‖ = 1) ∧
      ∑ j, (if b j then w' j else 0) = 1 ∧ ∑ j, (if b j then 0 else w' j) = 1 ∧
      ∀ j F, ((gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).K j)ᴴ * F *
        (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).K j =
        ((w' j : ℝ) : ℂ) • ((D (θ j) * wk (1 / 3) (b j))ᴴ * F * (D (θ j) * wk (1 / 3) (b j))) := by
  obtain ⟨hA, hB, hAB⟩ := weakCoin_fit s.2.1 s.2.2
  have hnA : Complex.normSq (cpart true (weakCoin s.2.1 s.2.2)) ≠ 0 := (Complex.normSq_pos.mpr hA).ne'
  have hnB : Complex.normSq (cpart false (weakCoin s.2.1 s.2.2)) ≠ 0 := (Complex.normSq_pos.mpr hB).ne'
  refine weak_of_ratio_turns (n := 4) _ (gadget_complete _ _ _ _ _ _ (normSq_scale _ (wTotal_pos s))) _
    (fun j => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) _ ?_ (fun j F => worldWeak_shape s F j)
  intro j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_div,
      Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul] <;>
    first
      | exact (ratio_two_or_half _ _ hnA hnB hAB).1
      | exact (ratio_two_or_half _ _ hnA hnB hAB).2

/-- At every situation, whichever way carries, the one world's clean gadget, x-reading, quarter word and weak gadget
give the fragment of labelled trees of them a sound representation of rank two meeting the closure reading. -/
theorem the_one_worlds_four_instruments_give_the_labelled_trees_a_sound_representation_meeting_the_closure_reading :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s) ∧
      ∀ s0 : Sit, ∃ R : APFTarget.SoundRep (APFSib.Measure.ltreeFragment (fun _ => Fin 4) sem s0), R.n = 2 ∧
        APFTarget.KSaturationClosure R := by
  refine ⟨fun s => ![
      ⟨(gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).n,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).K,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (gTotal_pos s))⟩,
      ⟨(xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).n,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).K,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).next,
        xread_complete _ _ _ _ _ _ _ _ (readCoin_fit s.2.1 s.2.2).1 (readCoin_fit s.2.1 s.2.2).2.1
          (normSq_scale 8 (by norm_num))⟩,
      ⟨(quarterRaw s).n, (quarterRaw s).K, (quarterRaw s).next, quarterRaw_sum s⟩,
      ⟨(gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).n,
        (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).K,
        (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (wTotal_pos s))⟩],
    fun s => (worldGadget_eq s).symm, fun s => (worldXread_eq s).symm, fun _ => rfl,
    fun s => (worldWeak_eq s).symm, fun s0 => ?_⟩
  refine the_fragment_of_labelled_trees_of_the_four_shapes_has_a_sound_representation_meeting_the_closure_reading
    (2 / 3) (by norm_num) ?_ ?_ ?_ ?_ s0
  · intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB hfree
      (normSq_scale _ (gTotal_pos s))
    exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro s
    obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
    obtain ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩ := xread_reading_shape (s.2.1 + 1) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2
      (readCoin s.2.1 s.2.2) (scale 8) (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))
    exact ⟨1, v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩
  · intro s
    obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, h⟩ := quarterRaw_shape s
    exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, h⟩
  · intro s
    obtain ⟨w', θ, b, h1, h2, h3, h4, h5⟩ := world_weak_has_the_weak_shape s
    exact ⟨3, w', θ, b, h1, h2, h3, h4, h5⟩

end APFSib.WorldClosure
