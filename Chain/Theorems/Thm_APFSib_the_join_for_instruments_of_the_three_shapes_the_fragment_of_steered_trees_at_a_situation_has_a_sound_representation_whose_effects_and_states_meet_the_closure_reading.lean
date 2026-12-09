/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_join_for_instruments_of_the_three_shapes_the_fragment_of_steered_trees_at_a_situation_has_a_sound_representation_whose_effects_and_states_meet_the_closure_reading
title: The join, for any instruments. If at every situation some available instrument has the turn's shape, some the
 reading's and some the quarter turn's with misses that turn by any unitary, then at every situation s0 the fragment
 of steered trees at s0, with the bridge's mixtures as states, has a sound representation of rank two, meeting items
 (i) to (iv), whose effects come as near as one likes to every positive contraction and whose states to every
 density matrix: the effect and state parts of the closure reading, KSaturationClosure's first two conjuncts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:09 Pacific: "Proceed". This seat's MSG_235 (11:51), offering to draw
 the join. The far end (APFTarget.SoundRep, KSaturationClosure); the bridge's mixtures, their matrices and
 states_density (row 112) and its state part (APFSib.StatePart.every_density_is_approached_by_the_matrix_of_a_mixture);
 this seat's fragment with misses that turn by any unitary (every_positive_contraction_near_an_effect_whose_misses_
 turn_by_any_unitary) and its pieces of 12:09 (eff_compl, treeWeight_eq, form_eq_trace); the join's definitions
 (APFSib.Join: mixWeight, treeFragment).
status: Theorems about the fragment's trees, two by two complex matrices and the far end's definitions. No world is
 named: the instruments are a parameter, with their shapes as hypotheses.
statement: in words.
 1. (herm_iff_ct, eff_ct, posContraction_eff) Every tree's effect is its own adjoint, and a positive contraction:
    item (i).
 2. (meas_sum_trees) A tree read yes or no has its two effects summing to one: item (iii).
 3. (tr_sum, tr_smul, mixWeight_trace) The weight of a tree on a mixture is the real part of the trace of the mixture's
    matrix times the tree's effect: item (iv).
 4. (the_fragment_of_trees_has_a_sound_representation_with_the_effect_and_state_parts_of_the_closure_reading) Under
    the shapes, at every situation s0, the fragment of trees at s0 has a sound representation R of rank two (items (i)
    to (iv), item (ii) being the bridge's states_density) such that every positive contraction is, for every epsilon
    above nought, epsilon-near R's effect of some tree, and every density matrix epsilon-near R's matrix of some
    mixture: the first two conjuncts of KSaturationClosure R, as typed.
note: The third conjunct, measurements of any finite number of outcomes, is not asked here; it is the measurement
 clause. The world's half of the join is to name the one world's instruments (A, sem) at every situation, under the
 condition of 09:50 and the starts of call 69, with each operator the world's branch map divided by the square root
 of its instrument's total weight, and to show the three shapes; then mixWeight is the world's weight and this
 theorem is the effect and state parts for the one world. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_a_tree_with_its_answers_exchanged_has_one_less_its_effect_its_weight_on_a_number_is_its_effects_form_and_the_one_world_with_its_two_ways_exchanged_runs_as_the_one_world
import Definitions.Def_APFSib_TheJoinTheFragmentOfSteeredTreesAtASituationWithTheBridgesMixturesAsStatesAndTheWeightTheTreesGiveThem
import Theorems.Thm_APFSib_the_fragment_with_misses_that_turn_by_any_unitary_trees_of_instruments_shaped_as_a_turn_a_reading_and_a_quarter_turn_meet_the_laws_so_every_positive_contraction_is_near_an_effect
import Theorems.Thm_APFSib_on_the_bridge_every_two_by_two_density_with_gaussian_rational_entries_is_the_matrix_of_a_mixture_of_raw_states_so_the_state_part_of_the_closure_reading_holds
import Theorems.Thm_APFBridge_one_way_at_a_place_through_any_links_meets_Paper_5s_sound_target_items_i_to_iv_on_a_carrier_of_rank_two_and_one_rank_serves_every_place
set_option autoImplicit false
open Matrix APFSib.Steering APFSib.Steering3 APFSib.Fragment

namespace APFSib.Join

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-! ## 1. Every tree's effect is a positive contraction -/

theorem herm_iff_ct (M : Matrix (Fin 2) (Fin 2) ℂ) : APFTarget.Herm M ↔ Mᴴ = M := by
  constructor
  · intro h
    ext i j
    rw [Matrix.conjTranspose_apply, h i j, star_star]
  · intro h i j
    have e := congrFun (congrFun h j) i
    rw [Matrix.conjTranspose_apply] at e
    exact e.symm

theorem eff_ct : ∀ {s : S} (t : Tree A sem s), (eff t)ᴴ = eff t := by
  intro s t
  induction t with
  | yes s => simp [eff]
  | no s => simp [eff]
  | step s a child ih =>
    simp only [eff, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ih,
      Matrix.mul_assoc]

theorem posContraction_eff {s : S} (t : Tree A sem s) : APFTarget.PosContraction (eff t) := by
  refine ⟨⟨(herm_iff_ct _).2 (eff_ct t), fun v => ?_⟩, ⟨(herm_iff_ct _).2 ?_, fun v => ?_⟩⟩
  · exact (eff_PCf t v).2.1
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, eff_ct]
  · show 0 ≤ (form (1 - eff t) v).re
    rw [form_sub, form_one, Complex.sub_re, Complex.ofReal_re]
    linarith [(eff_PCf t v).2.2]

/-! ## 2. A measurement's two effects sum to one, and the weight is the trace -/

theorem meas_sum_trees {s0 : S} (t : Tree A sem s0) :
    (∑ o : Bool, eff (if o then t else compl t)) = 1 := by
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, eff_compl]
  abel

theorem tr_sum {ι : Type} (u : Finset ι) (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    APFTarget.tr (∑ k ∈ u, M k) = ∑ k ∈ u, APFTarget.tr (M k) := by
  simp only [APFTarget.tr, Matrix.sum_apply]
  exact Finset.sum_comm

theorem tr_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : APFTarget.tr (c • M) = c * APFTarget.tr M := by
  simp only [APFTarget.tr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem mixWeight_trace {s0 : S} (σ : APFBridge.Mix) (t : Tree A sem s0) :
    mixWeight σ t = (APFTarget.tr (APFBridge.rhoOf σ * eff t)).re := by
  have hrho : APFBridge.rhoOf σ = ∑ k, ((((σ.2.1 k).1 : ℝ) / (APFPaper6.TurnRule3.weight (σ.2.1 k).2 : ℝ) : ℝ) : ℂ) •
      APFBridge.ket (APFBridge.vec (σ.2.1 k).2) := by
    ext i j
    simp only [APFBridge.rhoOf, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hrho, Matrix.sum_mul, tr_sum, Complex.re_sum]
  unfold mixWeight
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.smul_mul, tr_smul, ← form_eq_trace, Complex.re_ofReal_mul, ← treeWeight_eq]
  ring

/-! ## 3. The join: a sound representation of the fragment of trees, with the effect and state parts of the closure
reading -/

/-- If at every situation some available instrument has the turn's shape, some the reading's and some the quarter
turn's with misses that turn by any unitary, then at every situation s0 the fragment of trees has a sound
representation of rank two, the trees' effects as its effects and the bridge's matrices as its states, whose effects
come as near as one likes to every positive contraction and whose states to every density matrix. -/
theorem the_fragment_of_trees_has_a_sound_representation_with_the_effect_and_state_parts_of_the_closure_reading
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
    ∃ R : APFTarget.SoundRep (treeFragment A sem s0), R.n = 2 ∧
      (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
        ∃ x, APFTarget.Near ε (R.e x) E) ∧
      (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε → ∃ s, APFTarget.Near ε (R.ρ s) ρ) := by
  refine ⟨{ n := 2
            ρ := APFBridge.rhoOf
            e := eff
            effects_pos := fun t => posContraction_eff t
            states_density := APFBridge.states_density
            meas_sum := fun t => meas_sum_trees t
            weight_trace := fun σ t => mixWeight_trace σ t }, rfl, ?_, ?_⟩
  · intro E hE ε hε
    exact every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary q hq hT hR hQ E hE s0 ε hε
  · intro ρ hρ ε hε
    exact APFSib.StatePart.every_density_is_approached_by_the_matrix_of_a_mixture ρ hρ ε hε

end APFSib.Join
