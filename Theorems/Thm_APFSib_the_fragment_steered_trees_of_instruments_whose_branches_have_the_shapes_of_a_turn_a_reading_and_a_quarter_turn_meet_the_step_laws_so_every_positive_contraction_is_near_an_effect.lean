/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_fragment_steered_trees_of_instruments_whose_branches_have_the_shapes_of_a_turn_a_reading_and_a_quarter_turn_meet_the_step_laws_so_every_positive_contraction_is_near_an_effect
title: The fragment's logic. Every tree's effect is real in the form, between nought and the vector's size; an instrument followed by effects at the branches' situations gives an effect; and if at every situation the available instruments include one with the shape of a turn that never comes back, one with the shape of a reading along the second axis, and one with the shape of a balanced quarter turn with a sign whose chance of success is at least one q, then the trees' effects meet the step laws, and every positive contraction is as near as one likes to a tree's effect at every situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:32 Pacific: "Good proceed". This seat's NOTE of 10:34 (the fragment
 designed). This seat's definition file of the fragment (APFSib.Fragment), its steering-limit files of the morning
 (APFSib.Steering, APFSib.Steering2), and their lemmas on the form and on Small.
status: Theorems about two by two complex matrices, abstract situations and instruments, with the shapes as hypotheses.
 No world is named. That the one world's instruments have these shapes at every situation is a separate question.
statement: in words.
 1. (form_sum_conj, eff_PCf, eff_small) Every tree's effect is real in the form and between nought and the vector's
    size, so at most one in the form.
 2. (eff_mem, step_mem) Every tree's effect is an effect; an available instrument at s, followed at each branch by an
    effect at that branch's situation, gives the sum of K's conjugate times it times K, an effect at s.
 3. (fragment_meets_the_step_laws) If at every situation some available instrument has the shape of a turn (its
    branches end where it began, and each K's conjugate times F times K is its weight times F turned about the third
    axis, one branch's turn never coming back), some has the shape of a reading along the second axis (each branch
    gives its weight times the form of the next effect on a vector of length one, times the reading of the direction
    or its opposite), and some has the shape of a quarter turn (its branches split into successes, D alpha Q D beta
    with Q balanced and beta one or minus one, weighing at least q in all, and misses, turns about the third axis),
    then the effects meet the step laws.
 4. (every_positive_contraction_near_an_effect) So then, at every situation, every positive contraction is nearer
    than any epsilon above nought, in both parts of every entry, to a tree's effect.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation
import Theorems.Thm_APFSib_the_steering_limit_redrawn_a_turn_instrument_at_each_situation_and_a_sign_on_success_every_positive_contraction_is_near_members_of_any_family_meeting_the_step_laws

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Steering2

namespace APFSib.Fragment

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-! ## 1. Every tree's effect is between nought and one -/

theorem form_sum_conj (n : ℕ) (K : Fin n → M2) (F : Fin n → M2) (x : Fin 2 → ℂ) :
    form (∑ j, (K j)ᴴ * F j * K j) x = ∑ j, form (F j) (K j *ᵥ x) := by
  rw [form_finsum]; exact Finset.sum_congr rfl (fun j _ => form_conj _ _ _)

theorem eff_PCf : ∀ {s : S} (t : Tree A sem s), PCf (eff t) := by
  intro s t
  induction t with
  | yes s =>
    intro x
    simp only [eff]
    rw [form_one]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact nsq_nonneg x, by rw [Complex.ofReal_re]⟩
  | no s =>
    intro x
    simp only [eff]
    rw [form_zero]
    exact ⟨rfl, le_rfl, nsq_nonneg x⟩
  | step s a child ih =>
    intro x
    simp only [eff]
    rw [form_sum_conj]
    have hsum : ∑ j, nsq ((sem s a).K j *ᵥ x) = nsq x := by
      have h := form_sum_conj (sem s a).n (sem s a).K (fun _ => 1) x
      simp only [Matrix.mul_one] at h
      rw [(sem s a).sum_one, form_one] at h
      simp only [form_one] at h
      exact_mod_cast h.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.im_sum]; exact Finset.sum_eq_zero (fun j _ => (ih j _).1)
    · rw [Complex.re_sum]; exact Finset.sum_nonneg (fun j _ => (ih j _).2.1)
    · rw [Complex.re_sum, ← hsum]; exact Finset.sum_le_sum (fun j _ => (ih j _).2.2)

theorem eff_small {s : S} (t : Tree A sem s) : Small 1 (eff t) := small_of_PCf (eff_PCf t)

/-! ## 2. Instruments followed by effects -/

theorem step_mem (s : S) (a : A s) (F : Fin (sem s a).n → M2)
    (hF : ∀ j, F j ∈ Effects A sem ((sem s a).next j)) :
    (∑ j, ((sem s a).K j)ᴴ * F j * (sem s a).K j) ∈ Effects A sem s := by
  choose t ht using hF
  exact ⟨Tree.step s a t, by simp only [eff, ht]⟩

theorem mem_PCf {s : S} {F : M2} (h : F ∈ Effects A sem s) : PCf F := by
  obtain ⟨t, rfl⟩ := h; exact eff_PCf t

/-! ## 3. Instruments of the three shapes give the step laws -/

/-- If at every situation some available instrument has each of the three shapes, the trees' effects meet the step
laws. -/
theorem fragment_meets_the_step_laws (q : ℝ) (hq : 0 < q)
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
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inl i)))ᴴ * F * (sem s a).K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α i) * Q * D (β i))ᴴ * F * (D (α i) * Q * D (β i)))) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inr i)))ᴴ * F * (sem s a).K (e.symm (Sum.inr i)) =
        ((wM i : ℝ) : ℂ) • ((D (γ i))ᴴ * F * D (γ i)))) :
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
  · obtain ⟨a, m, m', e, Q, wS, α, β, wM, γ, hQ1, h00, h01, hwS, hwM, hqS, hsum, hα, hβ, hγ, hKS, hKM⟩ := hQ s
    refine ⟨Q, hQ1, h00, h01, m, wS, α, β, fun i => (sem s a).next (e.symm (Sum.inl i)), m', wM, γ,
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
          ∑ i, ((wM i : ℝ) : ℂ) • ((D (γ i))ᴴ * FM i * D (γ i)) := by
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
theorem every_positive_contraction_near_an_effect (q : ℝ) (hq : 0 < q)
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
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inl i)))ᴴ * F * (sem s a).K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α i) * Q * D (β i))ᴴ * F * (D (α i) * Q * D (β i)))) ∧
      (∀ i F, ((sem s a).K (e.symm (Sum.inr i)))ᴴ * F * (sem s a).K (e.symm (Sum.inr i)) =
        ((wM i : ℝ) : ℂ) • ((D (γ i))ᴴ * F * D (γ i))))
    (E : M2) (hE : APFTarget.PosContraction E) (s : S) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Tree A sem s, APFTarget.Near ε (eff t) E := by
  obtain ⟨L⟩ := fragment_meets_the_step_laws q hq hT hR hQ
  obtain ⟨F, ⟨t, rfl⟩, hF⟩ := every_positive_contraction_near_a_member L E hE s ε hε
  exact ⟨t, hF⟩

end APFSib.Fragment
