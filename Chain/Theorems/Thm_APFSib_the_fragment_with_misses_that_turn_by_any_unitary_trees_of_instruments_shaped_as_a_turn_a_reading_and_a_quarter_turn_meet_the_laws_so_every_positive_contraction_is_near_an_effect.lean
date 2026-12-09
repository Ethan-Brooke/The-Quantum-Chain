/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_fragment_with_misses_that_turn_by_any_unitary_trees_of_instruments_shaped_as_a_turn_a_reading_and_a_quarter_turn_meet_the_laws_so_every_positive_contraction_is_near_an_effect
title: The fragment's logic with misses that turn by any unitary. If at every situation some available instrument has
 the turn's shape, some the reading's, and some the quarter turn's with misses that turn by any unitary, the trees'
 effects meet the steering limit's laws as widened, so every positive contraction is near a tree's effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 11:38 Pacific: "Good proceed". The builder's NOTE of 11:16 and MSG_231;
 this seat's MSG_232. This seat's fragment theorem file (row 145, b8c97df0…), whose lemmas on the trees (eff_PCf,
 eff_small, step_mem, mem_PCf) this file imports, and whose two theorems on the laws it carries with the quarter
 shape's misses read as any unitary W i in place of D (gamma i), against the laws of the steering limit whose misses
 turn by any unitary (APFSib.Steering3). No other line of either proof changes. The fragment's definitions are
 unchanged.
status: Theorems about two by two complex matrices, the fragment's trees of available instruments, and the shapes of
 the instruments as hypotheses. No world is named.
statement: in words.
 1. (fragment_meets_the_step_laws_whose_misses_turn_by_any_unitary) As row 145's fragment_meets_the_step_laws, with
    the quarter shape's misses having K's sandwich of every F equal to wM i times W i's sandwich of F, W i unitary:
    the trees' effects meet the step laws of APFSib.Steering3.
 2. (every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary) So at every situation every positive
    contraction is nearer than any epsilon above nought, in both parts of every entry, to a tree's effect.
note: The quarter word's misses after the mark on the same side, D(gamma), and on opposite sides, X D(gamma), are
 both of this shape. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_fragment_steered_trees_of_instruments_whose_branches_have_the_shapes_of_a_turn_a_reading_and_a_quarter_turn_meet_the_step_laws_so_every_positive_contraction_is_near_an_effect
import Theorems.Thm_APFSib_the_steering_limit_whose_misses_turn_by_any_unitary_a_turn_instrument_at_each_situation_a_sign_on_success_every_positive_contraction_is_near_members_of_any_family_meeting_the_laws

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Steering3

namespace APFSib.Fragment

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-! ## 1. The trees' effects meet the laws whose misses turn by any unitary -/

/-- If at every situation some available instrument has each of the three shapes, the trees' effects meet the step
laws. -/
theorem fragment_meets_the_step_laws_whose_misses_turn_by_any_unitary (q : ℝ) (hq : 0 < q)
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
        ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i))) :
    Nonempty (StepLaws (Effects A sem)) := by
  choose aT w u j0 hnext hw hws hu h0 h1 hfree hK using hT
  refine ⟨{ zero_mem := fun s => ⟨Tree.no s, rfl⟩, one_mem := fun s => ⟨Tree.yes s, rfl⟩, bnd := fun s X hX => small_of_PCf (mem_PCf hX), turnAt := fun s => ?_, read := fun s => ?_, q := q, q_pos := hq, quarter := fun s => ?_ }⟩
  · exact {
      n := (sem s (aT s)).n
      w := w s
      u := u s
      w_nonneg := hw s
      w_sum := hws s
      u_unit := hu s
      j0 := j0 s
      w0_pos := h0 s
      w0_lt := h1 s
      u0_free := hfree s
      turn := fun F hF => by
        have h := step_mem s (aT s) F (fun j => by rw [hnext s j]; exact hF j)
        simp only [hK s] at h
        exact h }
  · obtain ⟨a, v, wR, pos, x, hv, hwR, hx, hp, hn, hKR⟩ := hR s
    refine ⟨v, (sem s a).n, wR, pos, x, (sem s a).next, hv, hwR, hx, hp, hn, fun F hF => ?_⟩
    have h := step_mem s a F hF
    have e : (∑ j, ((sem s a).K j)ᴴ * F j * (sem s a).K j) =
        ∑ j, ((wR j * (form (F j) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v) :=
      Finset.sum_congr rfl (fun j _ => hKR j (F j) (mem_PCf (hF j)))
    rwa [e] at h
  · obtain ⟨a, m, m', e, Q, wS, α, β, wM, Wm, hQ1, h00, h01, hwS, hwM, hqS, hsum, hα, hβ, hγ, hKS, hKM⟩ := hQ s
    refine ⟨Q, hQ1, h00, h01, m, wS, α, β, fun i => (sem s a).next (e.symm (Sum.inl i)), m', wM, Wm,
      fun i => (sem s a).next (e.symm (Sum.inr i)), hwS, hwM, hqS, hsum, hα, hβ, hγ, fun FS FM hFS hFM => ?_⟩
    set F : Fin (sem s a).n → M2 := fun j => Sum.elim FS FM (e j) with hFdef
    have hF : ∀ j, F j ∈ Effects A sem ((sem s a).next j) := by
      intro j
      rcases h : e j with i | i
      · have hj : j = e.symm (Sum.inl i) := by rw [← h, Equiv.symm_apply_apply]
        simp only [hFdef, h, Sum.elim_inl]
        rw [hj]; exact hFS i
      · have hj : j = e.symm (Sum.inr i) := by rw [← h, Equiv.symm_apply_apply]
        simp only [hFdef, h, Sum.elim_inr]
        rw [hj]; exact hFM i
    have h := step_mem s a F hF
    have e2 : (∑ j, ((sem s a).K j)ᴴ * F j * (sem s a).K j) =
        ∑ i, ((wS i : ℝ) : ℂ) • ((D (α i) * Q * D (β i))ᴴ * FS i * (D (α i) * Q * D (β i))) +
          ∑ i, ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * FM i * Wm i) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hFdef, Equiv.apply_symm_apply, Sum.elim_inl]
        exact hKS i (FS i)
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hFdef, Equiv.apply_symm_apply, Sum.elim_inr]
        exact hKM i (FM i)
    rwa [e2] at h

/-! ## 4. Every positive contraction is near a tree's effect -/

/-- Under the same shapes, at every situation, every positive contraction is nearer than any ε above nought, in both
parts of every entry, to a tree's effect. -/
theorem every_positive_contraction_near_an_effect_whose_misses_turn_by_any_unitary (q : ℝ) (hq : 0 < q)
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
    (E : M2) (hE : APFTarget.PosContraction E) (s : S) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Tree A sem s, APFTarget.Near ε (eff t) E := by
  obtain ⟨L⟩ := fragment_meets_the_step_laws_whose_misses_turn_by_any_unitary q hq hT hR hQ
  obtain ⟨F, ⟨t, rfl⟩, hF⟩ := every_positive_contraction_near_a_member L E hE s ε hε
  exact ⟨t, hF⟩

end APFSib.Fragment
