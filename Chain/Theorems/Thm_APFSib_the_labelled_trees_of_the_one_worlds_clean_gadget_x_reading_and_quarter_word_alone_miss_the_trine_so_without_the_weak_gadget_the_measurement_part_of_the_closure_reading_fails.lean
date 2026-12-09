/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_the_labelled_trees_of_the_one_worlds_clean_gadget_x_reading_and_quarter_word_alone_miss_the_trine_so_without_the_weak_gadget_the_measurement_part_of_the_closure_reading_fails
title: The labelled trees of the one world's clean gadget, x-reading and quarter word alone miss the trine, so without
 the weak gadget the measurement part of the closure reading fails
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 21:54 Pacific: "Good proceed". This seat's MSG_265 (21:59), which
 proposes this piece. The builder's pass 303, row 169 (trineVec, trineScore, simFam, trine; leaf_in, mix_mem,
 reading_mem, nsq_trine, trine_pcf, trine_sum, trine_score), whose bound this file carries to the world's trees.
 This seat's MSG_246 (the obstruction, on paper). The builder's row 160 (the world's three instruments and their
 shapes, whose sem and shape steps this one follows). Sib's M0 (labelled trees and their representation).
status: PROVED, from the files named; no hypothesis.
statement: in words.
 1. (posContraction_of_PCf, entry_le_of_near, simFam_far) A PCf matrix is a positive contraction. Nearness below ε in
    both parts of every entry bounds every entry by 2ε. No member of row 169's family is Small to a twenty-fifth from
    the trine at every outcome.
 2. (eff_yesAt_leaf, eff_yesAt_perm_sum, tree_tuple_in_simFam) Take instruments each of which is either a mixture of
    unitary turns or a reading along the second axis. Every three-outcome labelled tree of them, its outcomes
    relabelled by any bijection, gives a tuple of row 169's family.
 3. (no_labelled_tree_is_near_the_trine) So no such tree has its three effects nearer than a hundredth, in both parts
    of every entry, to the trine's, under any relabelling.
 4. (mix_of_quarter) A balanced quarter step, its successes and misses together, is a mixture of unitary turns.
 5. (the_fragment_of_labelled_trees_of_the_three_shapes_misses_the_trine) For instruments of the three shapes, every
    one of them a mixture of unitary turns or a reading: no tree is a hundredth near the trine, and M0's
    representation meets the effect and state parts of the closure reading but not its measurement part.
 6. (the_one_worlds_gadget_x_reading_and_quarter_word_alone_miss_the_trine) For row 160's instruments, the world's
    clean gadget, x-reading and quarter word at every situation, the same holds.
note: This is MSG_246's obstruction typed for the one world. Beside row 171 it is the pair for the world itself: with
 the weak gadget the world's trees meet the closure reading, measurements included; without it, they miss the trine.
 It speaks of M0's representation, not of every representation of the fragment. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFOne_at_every_situation_the_one_worlds_clean_gadget_x_reading_and_quarter_word_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_effect_and_state_parts
import Theorems.Thm_APFOne_a_family_meeting_the_tuple_laws_with_a_turn_that_never_comes_back_a_reading_and_a_balanced_quarter_turn_misses_the_trine

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Fragment APFSib.Measure APFSib.Tuple APFOne.NoGo
open scoped ComplexConjugate

namespace APFSib.WorldNoGo

/-- A PCf matrix is a positive contraction. -/
theorem posContraction_of_PCf (E : M2) (h : PCf E) : APFTarget.PosContraction E := by
  have hH : Eᴴ = E := APFOne.Core.herm_of_PCf E h
  have hHerm : ∀ i j, E j i = star (E i j) := fun i j => by
    have := congrFun (congrFun hH i) j
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, star_star]
  refine ⟨⟨hHerm, fun v => (h v).2.1⟩, ⟨fun i j => ?_, fun v => ?_⟩⟩
  · rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, hHerm i j, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]
  · have e : (∑ i, ∑ j, star (v i) * (1 - E) i j * v j) = form (1 - E) v := rfl
    rw [e, form_sub, form_one, Complex.sub_re, Complex.ofReal_re]
    linarith [(h v).2.2]

/-- A matrix whose entries are nearer than ε in both parts has every entry of size at most 2ε. -/
theorem entry_le_of_near {ε : ℝ} {X Y : M2} (h : APFTarget.Near ε X Y) (i j : Fin 2) : ‖(X - Y) i j‖ ≤ 2 * ε := by
  rw [Matrix.sub_apply]
  have := Complex.norm_le_abs_re_add_abs_im (X i j - Y i j)
  linarith [(h i j).1, (h i j).2]

/-- No member of the no-go family is a twenty-fifth near the trine at every outcome. -/
theorem simFam_far {G : Fin 3 → M2} (hG : G ∈ simFam ()) : ¬ ∀ o, Small (1 / 25) (G o - trine o) := by
  intro hs
  have hb := hG.2.2 1 (by simp)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hb
  have hlow : ∀ o, (form (trine o) (trineVec o)).re - 1 / 25 ≤ (form (G o) (trineVec o)).re := fun o => by
    have := hs o (trineVec o)
    rw [nsq_trine, mul_one, form_sub] at this
    have h2 := Complex.abs_re_le_norm (form (G o) (trineVec o) - form (trine o) (trineVec o))
    rw [Complex.sub_re] at h2
    have := abs_le.mp (h2.trans this)
    linarith [this.1]
  have hsum : trineScore trine - 3 / 25 ≤ trineScore G := by
    unfold trineScore
    simp only [Fin.sum_univ_three]
    linarith [hlow 0, hlow 1, hlow 2]
  rw [trine_score] at hsum
  have hs3 : Real.sqrt 3 < 1.76 := by
    have h0 := Real.sqrt_nonneg 3
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  linarith

section Generic

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-- A leaf's outcome effects, relabelled by a bijection, are a leaf tuple. -/
theorem eff_yesAt_leaf (π : Fin 3 ≃ Fin 3) (s : S) (o' : Fin 3) :
    (fun o => eff (yesAt (π o) (LTree.leaf (A := A) (sem := sem) s o'))) = leafTup (π.symm o') := by
  funext o
  unfold leafTup
  by_cases h : o' = π o
  · have h' : o = π.symm o' := by rw [h, Equiv.symm_apply_apply]
    rw [if_pos h', h, yesAt_leaf_self]; rfl
  · have h' : ¬ o = π.symm o' := fun h2 => h (by rw [h2, Equiv.apply_symm_apply])
    rw [if_neg h', yesAt_leaf_other s (π o) o' h]; rfl

/-- A labelled tree's outcome effects, relabelled by a bijection, sum to one. -/
theorem eff_yesAt_perm_sum (π : Fin 3 ≃ Fin 3) {s : S} (t : LTree A sem 3 s) :
    ∑ o, eff (yesAt (π o) t) = 1 := by
  rw [Equiv.sum_comp π (fun o => eff (yesAt o t))]
  exact eff_yesAt_sum t

/-- For instruments each a mixture of unitary turns or a reading along the second axis, every three-outcome labelled
tree, its outcomes relabelled by any bijection, gives a tuple of the no-go family. -/
theorem tree_tuple_in_simFam
    (hShape : ∀ s (a : A s),
      (∃ (w : Fin (sem s a).n → ℝ) (W : Fin (sem s a).n → M2), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        (∀ j, (W j)ᴴ * W j = 1) ∧
        ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j = ((w j : ℝ) : ℂ) • ((W j)ᴴ * F * W j)) ∨
      (∃ (v : ℂ) (wR : Fin (sem s a).n → ℝ) (pos : Fin (sem s a).n → Bool) (x : Fin (sem s a).n → (Fin 2 → ℂ)),
        ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
        ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
        ∀ j F, PCf F → ((sem s a).K j)ᴴ * F * (sem s a).K j =
          ((wR j * (form F (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)))
    (π : Fin 3 ≃ Fin 3) : ∀ {s : S} (t : LTree A sem 3 s), (fun o => eff (yesAt (π o) t)) ∈ simFam ()
  | _, .leaf s o' => by rw [eff_yesAt_leaf]; exact leaf_in _
  | _, .step s a child => by
      have IH : ∀ j, (fun o => eff (yesAt (π o) (child j))) ∈ simFam () := fun j =>
        tree_tuple_in_simFam hShape π (child j)
      have hstep : (fun o => eff (yesAt (π o) (LTree.step s a child))) =
          fun o => ∑ j, ((sem s a).K j)ᴴ * eff (yesAt (π o) (child j)) * (sem s a).K j := rfl
      rw [hstep]
      rcases hShape s a with ⟨w, W, hw, hws, hW, hK⟩ | ⟨v, wR, pos, x, hv, hwR, hx, hp1, hp2, hK⟩
      · have e : (fun o => ∑ j, ((sem s a).K j)ᴴ * eff (yesAt (π o) (child j)) * (sem s a).K j) =
            fun o => ∑ j, ((w j : ℝ) : ℂ) • ((W j)ᴴ * eff (yesAt (π o) (child j)) * W j) := by
          funext o; exact Finset.sum_congr rfl (fun j _ => hK j _)
        rw [e]
        exact mix_mem w hw hws W hW (fun j o => eff (yesAt (π o) (child j))) IH
      · have hP : ∀ j o, PCf (eff (yesAt (π o) (child j))) := fun j o =>
          PCf_of_posContraction _ (APFSib.Join.posContraction_eff _)
        set c : Fin (sem s a).n → Fin 3 → ℝ := fun j o => wR j * (form (eff (yesAt (π o) (child j))) (x j)).re
          with hc
        have hc0 : ∀ j o, 0 ≤ c j o := fun j o => mul_nonneg (hwR j) ((hP j o) (x j)).2.1
        have hcs : ∀ j, ∑ o, c j o = wR j := fun j => by
          simp only [hc]
          rw [← Finset.mul_sum, ← Complex.re_sum, ← APFSib.Steering.form_finsum, eff_yesAt_perm_sum, form_one,
            Complex.ofReal_re, hx j, mul_one]
        have e : (fun o => ∑ j, ((sem s a).K j)ᴴ * eff (yesAt (π o) (child j)) * (sem s a).K j) =
            fun o => (((∑ j, if pos j then c j o else 0 : ℝ) : ℂ)) • Py v +
              (((∑ j, if pos j then 0 else c j o : ℝ) : ℂ)) • Py (-v) := by
          funext o
          rw [Finset.sum_congr rfl (fun j _ => hK j _ (hP j o))]
          push_cast
          rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : pos j = true
          · simp [hj, hc]
          · simp [hj, hc]
        rw [e]
        refine reading_mem _ _ (fun o => Finset.sum_nonneg (fun j _ => by split_ifs; exacts [hc0 j o, le_refl 0]))
          ?_ (fun o => Finset.sum_nonneg (fun j _ => by split_ifs; exacts [le_refl 0, hc0 j o])) ?_ v hv
        · rw [Finset.sum_comm]
          rw [← hp1]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : pos j = true
          · simp only [hj, if_true]; exact hcs j
          · simp only [hj, Bool.false_eq_true, if_false, Finset.sum_const_zero]
        · rw [Finset.sum_comm]
          rw [← hp2]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : pos j = true
          · simp only [hj, if_true, Finset.sum_const_zero]
          · simp only [hj, Bool.false_eq_true, if_false]; exact hcs j

/-- For such instruments, no three-outcome labelled tree comes a hundredth near the trine, under any relabelling. -/
theorem no_labelled_tree_is_near_the_trine
    (hShape : ∀ s (a : A s),
      (∃ (w : Fin (sem s a).n → ℝ) (W : Fin (sem s a).n → M2), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        (∀ j, (W j)ᴴ * W j = 1) ∧
        ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j = ((w j : ℝ) : ℂ) • ((W j)ᴴ * F * W j)) ∨
      (∃ (v : ℂ) (wR : Fin (sem s a).n → ℝ) (pos : Fin (sem s a).n → Bool) (x : Fin (sem s a).n → (Fin 2 → ℂ)),
        ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
        ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
        ∀ j F, PCf F → ((sem s a).K j)ᴴ * F * (sem s a).K j =
          ((wR j * (form F (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)))
    {s0 : S} (t : LTree A sem 3 s0) (σ : Fin 3 ≃ Fin 3) :
    ¬ ∀ o, APFTarget.Near (1 / 100) (eff (yesAt o t)) (trine (σ o)) := by
  intro h
  apply simFam_far (tree_tuple_in_simFam hShape σ.symm t)
  intro o
  have h1 := h (σ.symm o)
  rw [Equiv.apply_symm_apply] at h1
  have hs := APFOne.Core.small_of_entries _ _ (entry_le_of_near h1)
  exact small_mono hs (by norm_num)

/-- A quarter step whose branches are weighted unitary turns, its successes and misses together, is a mixture of
unitary turns. -/
theorem mix_of_quarter {n m m' : ℕ} (K : Fin n → M2) (e : Fin n ≃ Fin m ⊕ Fin m') (Q : M2) (wS : Fin m → ℝ)
    (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2) (hQ : Qᴴ * Q = 1) (hwS : ∀ i, 0 ≤ wS i)
    (hwM : ∀ i, 0 ≤ wM i) (hsum : ∑ i, wS i + ∑ i, wM i = 1) (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ i, β i = 1 ∨ β i = -1)
    (hWm : ∀ i, (Wm i)ᴴ * Wm i = 1)
    (hS : ∀ i F, (K (e.symm (Sum.inl i)))ᴴ * F * K (e.symm (Sum.inl i)) =
      ((wS i : ℝ) : ℂ) • ((D (α i) * Q * D (β i))ᴴ * F * (D (α i) * Q * D (β i))))
    (hM : ∀ i F, (K (e.symm (Sum.inr i)))ᴴ * F * K (e.symm (Sum.inr i)) = ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i)) :
    ∃ (w : Fin n → ℝ) (W : Fin n → M2), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, (W j)ᴴ * W j = 1) ∧
      ∀ j F, (K j)ᴴ * F * K j = ((w j : ℝ) : ℂ) • ((W j)ᴴ * F * W j) := by
  have hu : ∀ i, (D (α i) * Q * D (β i))ᴴ * (D (α i) * Q * D (β i)) = 1 := by
    intro i
    have hb : ‖β i‖ = 1 := by rcases hβ i with h | h <;> simp [h]
    calc (D (α i) * Q * D (β i))ᴴ * (D (α i) * Q * D (β i))
        = (D (β i))ᴴ * (Qᴴ * ((D (α i))ᴴ * D (α i)) * Q) * D (β i) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [D_unitary _ (hα i), Matrix.mul_one, hQ, Matrix.mul_one, D_unitary _ hb]
  refine ⟨fun j => Sum.elim wS wM (e j), fun j => Sum.elim (fun i => D (α i) * Q * D (β i)) Wm (e j), ?_, ?_, ?_, ?_⟩
  · intro j
    show 0 ≤ Sum.elim wS wM (e j)
    cases e j with
    | inl i => exact hwS i
    | inr i => exact hwM i
  · rw [Equiv.sum_comp e (Sum.elim wS wM), Fintype.sum_sum_type]
    simpa using hsum
  · intro j
    show (Sum.elim (fun i => D (α i) * Q * D (β i)) Wm (e j))ᴴ * Sum.elim (fun i => D (α i) * Q * D (β i)) Wm (e j) = 1
    cases e j with
    | inl i => exact hu i
    | inr i => exact hWm i
  · intro j F
    obtain ⟨y, rfl⟩ := e.symm.surjective j
    cases y with
    | inl i => simp only [Equiv.apply_symm_apply, Sum.elim_inl]; exact hS i F
    | inr i => simp only [Equiv.apply_symm_apply, Sum.elim_inr]; exact hM i F

/-- For instruments of the three shapes, every one of them a mixture of unitary turns or a reading, the fragment of
labelled trees misses the trine, and M0's representation meets the effect and state parts of the closure reading but
not its measurement part. -/
theorem the_fragment_of_labelled_trees_of_the_three_shapes_misses_the_trine (q : ℝ) (hq : 0 < q)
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
    (hShape : ∀ s (a : A s),
      (∃ (w : Fin (sem s a).n → ℝ) (W : Fin (sem s a).n → M2), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        (∀ j, (W j)ᴴ * W j = 1) ∧
        ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j = ((w j : ℝ) : ℂ) • ((W j)ᴴ * F * W j)) ∨
      (∃ (v : ℂ) (wR : Fin (sem s a).n → ℝ) (pos : Fin (sem s a).n → Bool) (x : Fin (sem s a).n → (Fin 2 → ℂ)),
        ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
        ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
        ∀ j F, PCf F → ((sem s a).K j)ᴴ * F * (sem s a).K j =
          ((wR j * (form F (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v))) :
    (∀ (s0 : S) (t : LTree A sem 3 s0) (σ : Fin 3 ≃ Fin 3),
      ¬ ∀ o, APFTarget.Near (1 / 100) (eff (yesAt o t)) (trine (σ o))) ∧
    ∀ s0 : S, ∃ R : APFTarget.SoundRep (ltreeFragment A sem s0), R.n = 2 ∧
      (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
        ∃ x, APFTarget.Near ε (R.e x) E) ∧
      (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε → ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
      ¬ (∀ (k : ℕ) (Es : Fin k → Matrix (Fin R.n) (Fin R.n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
        (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε → ∃ (m : (ltreeFragment A sem s0).Ms)
          (σ : (ltreeFragment A sem s0).Out m ≃ Fin k),
          ∀ o, APFTarget.Near ε (R.e ((ltreeFragment A sem s0).effectOf m o)) (Es (σ o))) := by
  refine ⟨fun s0 t σ => no_labelled_tree_is_near_the_trine hShape t σ, fun s0 => ?_⟩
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
  · intro h
    obtain ⟨⟨k', t⟩, σ, hσ⟩ := h 3 trine (fun o => posContraction_of_PCf _ (trine_pcf o)) trine_sum (1 / 100)
      (by norm_num)
    obtain rfl : k' = 3 := Fin.equiv_iff_eq.mp ⟨σ⟩
    exact no_labelled_tree_is_near_the_trine hShape t σ hσ

end Generic

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFBridge

/-- At every situation, whichever way carries, the labelled trees of the one world's clean gadget, x-reading and
quarter word miss the trine: none comes a hundredth near it under any relabelling. So M0's representation of their
fragment meets the effect and state parts of the closure reading, and not its measurement part. -/
theorem the_one_worlds_gadget_x_reading_and_quarter_word_alone_miss_the_trine :
    ∃ sem : (s : Sit) → Fin 3 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ (s0 : Sit) (t : LTree (fun _ => Fin 3) sem 3 s0) (σ : Fin 3 ≃ Fin 3),
        ¬ ∀ o, APFTarget.Near (1 / 100) (eff (yesAt o t)) (trine (σ o))) ∧
      ∀ s0 : Sit, ∃ R : APFTarget.SoundRep (ltreeFragment (fun _ => Fin 3) sem s0), R.n = 2 ∧
        (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
          ∃ x, APFTarget.Near ε (R.e x) E) ∧
        (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
          ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
        ¬ (∀ (k : ℕ) (Es : Fin k → Matrix (Fin R.n) (Fin R.n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
          (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε → ∃ (m : (ltreeFragment (fun _ => Fin 3) sem s0).Ms)
            (σ : (ltreeFragment (fun _ => Fin 3) sem s0).Out m ≃ Fin k),
            ∀ o, APFTarget.Near ε (R.e ((ltreeFragment (fun _ => Fin 3) sem s0).effectOf m o)) (Es (σ o))) := by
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
      ⟨(quarterRaw s).n, (quarterRaw s).K, (quarterRaw s).next, quarterRaw_sum s⟩],
    fun s => (worldGadget_eq s).symm, fun s => (worldXread_eq s).symm, fun _ => rfl, ?_⟩
  refine the_fragment_of_labelled_trees_of_the_three_shapes_misses_the_trine (2 / 3) (by norm_num) ?_ ?_ ?_ ?_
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
  · intro s a
    fin_cases a
    · obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
      obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
        (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
        hfree (normSq_scale _ (gTotal_pos s))
      exact Or.inl ⟨wt, fun j => D (u j), h2, h3, fun j => D_unitary _ (h4 j), h8⟩
    · obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
      obtain ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩ := xread_reading_shape (s.2.1 + 1) (qAxis s.2.1)
        (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2
        (readCoin s.2.1 s.2.2) (scale 8) (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))
      exact Or.inr ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, hQ1, -, -, hwS, hwM, -, hsum, hα, hβ, hWm, hS, hM⟩ := quarterRaw_shape s
      exact Or.inl (mix_of_quarter _ e Qm wS α β wM Wm hQ1 hwS hwM hsum hα hβ hWm hS hM)

end APFSib.WorldNoGo
