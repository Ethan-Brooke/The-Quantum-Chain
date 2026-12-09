/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 295, 2026-11-29; not gated, not reviewed)
name: APFProc_process_trees_of_available_instruments_with_the_shapes_of_a_turn_and_a_quarter_turn_meet_the_step_laws_so_every_unitary_is_approached_by_a_process_tree
title: If at every situation some available instrument has the turn's shape and some the quarter turn's, as channels, the channels of the process trees meet the step laws; so every unitary is approached by a process tree at every situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:15 Pacific: "Let's return to our work proceed as advised"; 10:32:
 "Sb is done done". This seat's RULING of 08:27, piece 3; this seat's MSG_224 of 10:07. Def_APFProc_AProcessTreeOfAvailableInstrumentsItsChannelAndTheChannelsRealizedAtASituation (this pass); Sib's
 fragment theorem of 10:38 (fragment_meets_the_step_laws), whose hypotheses on the turn and the quarter turn these
 follow branch for branch in the picture of states; the step laws, approached_meets_the_laws and
 every_unitary_approached_by_members (pass 292, row 140).
status: Theorems about two by two complex matrices, process trees of available instruments, and the shapes of the
 instruments as hypotheses. No world is named.
statement: in words.
 1. (act_done, act_step, ad_smul_arg, act_smul) A process tree's channel, done and step; the channel of a matrix and
    so every process tree's channel is homogeneous.
 2. (realized_meets_the_step_laws) Suppose that, for one q above nought, at every situation s two available
    instruments have these shapes. The turn: every branch ends at s, and K j ρ K jᴴ = w j (D (u j) ρ D (u j)ᴴ) for
    every ρ, with weights at least nought summing to one, turns of length one, and one branch of weight strictly
    between nought and one whose turn never comes back. The quarter turn: its branches are split into successes and
    misses, with K ρ Kᴴ = wS i (D α Q D β) ρ (D α Q D β)ᴴ on the successes (Q balanced, β one or minus one, their
    weight at least q) and K ρ Kᴴ = wM i P ρ Pᴴ on the misses, with P either D γ or the exchange of the two parts
    times D γ, the weights summing to one. Then the channels of the process trees meet the step laws of pass 295,
    each branch going on from its next situation.
 3. (every_unitary_is_approached_by_a_process_tree) So for every situation s, every unitary M and every ε above nought,
    some process tree at s has a channel ε-near M's.
 4. (ad_scalar_smul) A branch whose operator is c times V acts as normSq c times V's channel: the form the world's
    branches give (c D(t) for the clean gadget, √2 times a unitary at the quarter word's meeting places), read into
    the shapes of 2.
note: Pass 295 redraws pass 294's file (row 143, matched by Sib): a miss may exchange the two parts first, as the
 quarter word's misses after the opposite-side mark do (this seat's NOTE of 11:16), and the doc comment of 3 names
 the unitary M, as Sib's nit of 11:09 asks. Sib's fragment theorem asks the same two shapes of an effect, Kᴴ F K, beside the reading; this file asks them of
 a state, K ρ Kᴴ, and needs no reading. For the world's branches, which are scalars times unitaries, both pictures
 follow at once. What is left of piece 3: that the one world, under the condition of 09:50 and the starts of call 69,
 makes available at every situation instruments of these shapes, with the branches of call 67 (row 144), this seat's
 quarter coins and Sib's symmetry of twelve classes (row 146). Not typed here: any of those. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFProc_AProcessTreeOfAvailableInstrumentsItsChannelAndTheChannelsRealizedAtASituation
import Theorems.Thm_APFProc_under_the_laws_of_a_turn_that_never_comes_back_and_a_balanced_quarter_turn_with_retries_every_unitary_channel_is_in_every_set

set_option autoImplicit false
open Matrix APFSib.Steering APFSib.Fragment APFProc.Channels

namespace APFProc.Trees

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

theorem act_done (s : S) (ρ : M2) : act (PTree.done (A := A) (sem := sem) s) ρ = ρ := rfl

theorem act_step (s : S) (a : A s) (child : (j : Fin (sem s a).n) → PTree A sem ((sem s a).next j)) (ρ : M2) :
    act (PTree.step s a child) ρ = ∑ j, act (child j) (ad ((sem s a).K j) ρ) := rfl

theorem ad_smul_arg (M : M2) (c : ℂ) (X : M2) : ad M (c • X) = c • ad M X := by
  simp only [ad, Matrix.mul_smul, Matrix.smul_mul]

/-- A process tree's channel is homogeneous. -/
theorem act_smul : ∀ {s : S} (t : PTree A sem s) (c : ℂ) (X : M2), act t (c • X) = c • act t X
  | _, .done _, c, X => rfl
  | _, .step s a child, c, X => by
    rw [act_step, act_step, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ad_smul_arg, act_smul (child j)]

/-- If at every situation some available instrument has the turn's shape and some the quarter turn's, as channels,
the channels of the process trees meet the step laws. -/
theorem realized_meets_the_step_laws (q : ℝ) (hq : 0 < q)
    (hT : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (u : Fin (sem s a).n → ℂ) (j0 : Fin (sem s a).n),
      (∀ j, (sem s a).next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j ρ, ad ((sem s a).K j) ρ = ((w j : ℝ) : ℂ) • ad (D (u j)) ρ)
    (hQ : ∀ s, ∃ (a : A s) (m m' : ℕ) (e : Fin (sem s a).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i, P i = D (γ i) ∨ P i = swapSides * D (γ i)) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inl i))) ρ = ((wS i : ℝ) : ℂ) • ad (D (α i) * Q * D (β i)) ρ) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inr i))) ρ = ((wM i : ℝ) : ℂ) • ad (P i) ρ)) :
    Nonempty (StepLaws (Realized A sem)) := by
  refine ⟨{ id_mem := ?_, turn := ?_, q := q, q_pos := hq, quarter := ?_ }⟩
  · intro s
    exact ⟨PTree.done s, rfl⟩
  · intro s
    obtain ⟨a, w, u, j0, hnext, hw0, hws, hu, h0, h1, hfree, hK⟩ := hT s
    refine ⟨(sem s a).n, w, u, j0, hw0, hws, hu, h0, h1, hfree, fun Ψ hΨ => ?_⟩
    have h' : ∀ j, ∃ t : PTree A sem ((sem s a).next j), act t = Ψ j := by
      intro j
      rw [hnext j]
      exact hΨ j
    choose t ht using h'
    refine ⟨PTree.step s a t, ?_⟩
    funext ρ
    rw [act_step]
    apply Finset.sum_congr rfl
    intro j _
    rw [hK j ρ, act_smul, ht j]
  · intro s
    obtain ⟨a, m, m', e, Q, wS, α, β, wM, γ, P, hQu, h0, h1, hwS, hwM, hqS, hsum, hα, hβ, hγ, hP, hKS, hKM⟩ := hQ s
    refine ⟨Q, hQu, h0, h1, m, wS, α, β, fun i => (sem s a).next (e.symm (Sum.inl i)), m', wM, γ, P,
      fun i => (sem s a).next (e.symm (Sum.inr i)), hwS, hwM, hqS, hsum, hα, hβ, hγ, hP, fun ΨS ΨM hS hM => ?_⟩
    have h' : ∀ j, ∃ t : PTree A sem ((sem s a).next j), act t = Sum.elim ΨS ΨM (e j) := by
      intro j
      rcases h : e j with i | i
      · have hj : j = e.symm (Sum.inl i) := by rw [← h, Equiv.symm_apply_apply]
        rw [Sum.elim_inl, hj]
        exact hS i
      · have hj : j = e.symm (Sum.inr i) := by rw [← h, Equiv.symm_apply_apply]
        rw [Sum.elim_inr, hj]
        exact hM i
    choose t ht using h'
    refine ⟨PTree.step s a t, ?_⟩
    funext ρ
    rw [act_step, ← Equiv.sum_comp e.symm (fun j => act (t j) (ad ((sem s a).K j) ρ)), Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [hKS i ρ, act_smul, ht, Equiv.apply_symm_apply, Sum.elim_inl]
    · apply Finset.sum_congr rfl
      intro i _
      rw [hKM i ρ, act_smul, ht, Equiv.apply_symm_apply, Sum.elim_inr]

/-- So, with such instruments available, for every situation s, every unitary M and every ε above nought, some process
tree at s has a channel ε-near M's. -/
theorem every_unitary_is_approached_by_a_process_tree (q : ℝ) (hq : 0 < q)
    (hT : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (u : Fin (sem s a).n → ℂ) (j0 : Fin (sem s a).n),
      (∀ j, (sem s a).next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j ρ, ad ((sem s a).K j) ρ = ((w j : ℝ) : ℂ) • ad (D (u j)) ρ)
    (hQ : ∀ s, ∃ (a : A s) (m m' : ℕ) (e : Fin (sem s a).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i, P i = D (γ i) ∨ P i = swapSides * D (γ i)) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inl i))) ρ = ((wS i : ℝ) : ℂ) • ad (D (α i) * Q * D (β i)) ρ) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inr i))) ρ = ((wM i : ℝ) : ℂ) • ad (P i) ρ))
    (s : S) (M : M2) (hM : Mᴴ * M = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : PTree A sem s, NearC ε (act t) (ad M) := by
  obtain ⟨L⟩ := realized_meets_the_step_laws q hq hT hQ
  obtain ⟨Ψ, ⟨t, rfl⟩, hn⟩ := every_unitary_approached_by_members L s M hM ε hε
  exact ⟨t, hn⟩

/-- A branch whose operator is a scalar c times V acts as normSq c times V's channel: the form the world's branches
give, read into the shapes above. -/
theorem ad_scalar_smul (c : ℂ) (V ρ : M2) : ad (c • V) ρ = ((Complex.normSq c : ℝ) : ℂ) • ad V ρ := by
  simp only [ad, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]

end APFProc.Trees
