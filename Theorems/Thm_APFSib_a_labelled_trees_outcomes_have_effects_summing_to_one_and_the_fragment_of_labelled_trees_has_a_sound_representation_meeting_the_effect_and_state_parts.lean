/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_a_labelled_trees_outcomes_have_effects_summing_to_one_and_the_fragment_of_labelled_trees_has_a_sound_representation_meeting_the_effect_and_state_parts
title: A labelled tree's outcomes have effects summing to one; and for instruments of the three shapes, the fragment
 whose measurements are the labelled trees has a sound representation meeting the effect and state parts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 14:51 and 15:02 Pacific (as in the Def). The builder's MSG_245
 (14:52), point 2: the new obligation is meas_sum for the k-outcome trees, from each instrument's completeness. The
 Def drawn with this file; the join (row 152): posContraction_eff, mixWeight_trace, the effect part and the state part.
status: PROVED, from the Def and the files named.
statement: in words.
 1. (eff_yesAt_sum) For every labelled tree with k outcomes, the effects of its k yes/no trees sum to one.
 2. (yesAt_leaf_self, yesAt_leaf_other, yesAt_step) How an outcome's yes/no tree reads at a leaf and at a step.
 3. (the main theorem) For instruments of the three shapes, as in the join, the fragment whose measurements are the
    labelled trees has a sound representation of rank two whose effects come as near as one likes to every positive
    contraction and whose states to every density matrix.
note: The measurement part of the closure reading is not claimed here. This seat's MSG_246 (14:56) gives why it fails
 for instruments of the three shapes alone, and the weak reading that may lift it. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentsLabelledTreesEachLeafAnOutcomeOutOfKTheYesNoTreeOfAnOutcomeAndTheFragmentWhoseMeasurementsTheyAre
import Theorems.Thm_APFSib_the_join_for_instruments_of_the_three_shapes_the_fragment_of_steered_trees_at_a_situation_has_a_sound_representation_whose_effects_and_states_meet_the_closure_reading

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Steering3 APFSib.Fragment

namespace APFSib.Measure

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

theorem yesAt_leaf_self {k : ℕ} (s : S) (o : Fin k) :
    yesAt o (LTree.leaf (A := A) (sem := sem) s o) = Tree.yes s := by
  simp [yesAt]

theorem yesAt_leaf_other {k : ℕ} (s : S) (o o' : Fin k) (h : o' ≠ o) :
    yesAt o (LTree.leaf (A := A) (sem := sem) s o') = Tree.no s := by
  simp [yesAt, h]

theorem yesAt_step {k : ℕ} (o : Fin k) (s : S) (a : A s)
    (child : (j : Fin (sem s a).n) → LTree A sem k ((sem s a).next j)) :
    yesAt o (LTree.step s a child) = Tree.step s a (fun j => yesAt o (child j)) := rfl

/-- 1. A labelled tree's outcomes have effects summing to one. -/
theorem eff_yesAt_sum {k : ℕ} : ∀ {s : S} (t : LTree A sem k s), ∑ o : Fin k, eff (yesAt o t) = 1
  | _, .leaf s o' => by
      rw [Finset.sum_eq_single o']
      · rw [yesAt_leaf_self]; rfl
      · intro b _ hb
        rw [yesAt_leaf_other s b o' (Ne.symm hb)]; rfl
      · intro h; exact absurd (Finset.mem_univ o') h
  | _, .step s a child => by
      simp only [yesAt_step, eff]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, eff_yesAt_sum (child _), Matrix.mul_one]
      exact (sem s a).sum_one

/-- 3. For instruments of the three shapes, the fragment whose measurements are the labelled trees has a sound
representation of rank two meeting the effect and state parts. -/
theorem the_fragment_of_labelled_trees_has_a_sound_representation_with_the_effect_and_state_parts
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
    (s0 : S) :
    ∃ R : APFTarget.SoundRep (ltreeFragment A sem s0), R.n = 2 ∧
      (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
        ∃ x, APFTarget.Near ε (R.e x) E) ∧
      (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε → ∃ s, APFTarget.Near ε (R.ρ s) ρ) := by
  refine ⟨{ n := 2
            ρ := APFBridge.rhoOf
            e := eff
            effects_pos := fun t => APFSib.Join.posContraction_eff t
            states_density := APFBridge.states_density
            meas_sum := fun m => eff_yesAt_sum m.2
            weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t }, rfl, ?_, ?_⟩
  · intro E hE ε hε
    exact every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary q hq hT hR hQ E hE s0 ε hε
  · intro ρ hρ ε hε
    exact APFSib.StatePart.every_density_is_approached_by_the_matrix_of_a_mixture ρ hρ ε hε

end APFSib.Measure
