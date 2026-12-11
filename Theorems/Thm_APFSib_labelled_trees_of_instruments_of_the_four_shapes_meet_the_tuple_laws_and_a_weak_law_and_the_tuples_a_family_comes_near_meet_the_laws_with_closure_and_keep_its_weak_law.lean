/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_labelled_trees_of_instruments_of_the_four_shapes_meet_the_tuple_laws_and_a_weak_law_and_the_tuples_a_family_comes_near_meet_the_laws_with_closure_and_keep_its_weak_law
title: Labelled trees of instruments of the four shapes meet the tuple laws outcome by outcome and a weak law; and the
 tuples a family's members come near meet the laws with closure and keep its weak law
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:51 Pacific: "review complete chreck it out and continue". This
 seat's coordination NOTE (15:55), piece M1. The builder's NOTE of 19:26 (M3 on paper), section 3, and MSG_252 (19:28):
 what M3 asks of M1, namely the weak law with the phase absorbed by the target, readings for the leaves, mixtures,
 and the approached set closed and closed under weak composition. The tuple laws Def (this seat, 19:24); the labelled
 trees (row 160) and the fragment of steered trees (rows 145 and 149), whose proofs this file repeats outcome by
 outcome.
status: PROVED, from the Defs and the files named.
statement: in words. A family of tuples is labelled-trees' when its set at s holds, for each labelled tree t with k
 outcomes at s, the tuple whose o-th entry is the effect of t's yes/no tree at o.
 1. (wk_one_sub, weakAt_one_sub, hasWeak_one_sub) A weak reading of strength p is one of strength 1 - p with its
    outcomes named the other way round. So a weak law of strength 2/3 is one of strength 1/3.
 2. (nsq_wk, weak_nsq_sum, near_weak) For p between nought and one, a weak reading's branches, summed with their
    weights, leave a vector's size as it was; so sandwiching members nearer than δ gives a result nearer than δ.
 3. (labelled_trees_meet_the_tuple_step_laws) If at every situation some available instrument has each of the three
    shapes of the fragment (a turn, a reading, a quarter turn), the labelled trees' tuples meet the tuple step laws,
    for every number of outcomes.
 4. (labelled_trees_meet_the_weak_law) If at every situation some available instrument has the weak shape, each
    branch a weight times (D θ · wk p b)ᴴ F (D θ · wk p b), they meet the weak law of strength p.
 5. (tup_approached_laws, tup_approached_weak) For any family meeting the tuple step laws, the tuples its members come
    near meet the laws with closure; and if it meets a weak law of strength p between nought and one, they meet it
    too.
 6. (the last theorem) For labelled trees of instruments of the four shapes, the tuples they come near meet the tuple
    laws with closure and the weak law.
note: The weak gadget of row 159 is of the weak shape only after its branches, each a weight times a turn D(r) with r
 not of size one, are written as a weight times D(θ) · wk p b. That bridge is M4's, not this file's. Conjugation of
 an approached tuple by any unitary, and mixtures, are M2. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheTupleLawsFamiliesOfSetsOfKOutcomeTuplesTheLeafTurnReadingAndQuarterLawsOutcomeByOutcomeAWeakLawOfAStrengthAndTheApproachedTuples
import Theorems.Thm_APFSib_a_labelled_trees_outcomes_have_effects_summing_to_one_and_the_fragment_of_labelled_trees_has_a_sound_representation_meeting_the_effect_and_state_parts

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Steering3 APFSib.Fragment APFSib.Measure

namespace APFSib.Tuple

/-! ## 1. The weak filter: either way round, and what it leaves of a vector's size -/

theorem wk_one_sub (p : ℝ) (b : Bool) : wk (1 - p) b = wk p (!b) := by
  cases b <;> simp [wk, sub_sub_cancel]

/-- A weak reading of strength `p` is one of strength `1 - p` with its outcomes named the other way round. -/
theorem weakAt_one_sub {S : Type} {k : ℕ} (B : S → Set (Fin k → M2)) (p : ℝ) (s : S) (h : TupWeakAt B p s) :
    TupWeakAt B (1 - p) s := by
  obtain ⟨m, w, θ, b, t, hw, hθ, h1, h2, hG⟩ := h
  have e1 : ∀ j, (if (!b j) = true then w j else 0) = (if b j = true then 0 else w j) := by
    intro j; cases b j <;> simp
  have e2 : ∀ j, (if (!b j) = true then 0 else w j) = (if b j = true then w j else 0) := by
    intro j; cases b j <;> simp
  refine ⟨m, w, θ, fun j => !b j, t, hw, hθ, ?_, ?_, fun G hG' => ?_⟩
  · rw [Finset.sum_congr rfl (fun j _ => e1 j)]; exact h2
  · rw [Finset.sum_congr rfl (fun j _ => e2 j)]; exact h1
  · simpa only [wk_one_sub, Bool.not_not] using hG G hG'

theorem hasWeak_one_sub {S : Type} {k : ℕ} (B : S → Set (Fin k → M2)) (p : ℝ) :
    HasWeak B (1 - p) ↔ HasWeak B p := by
  constructor
  · intro h s; have := weakAt_one_sub B (1 - p) s (h s); rwa [sub_sub_cancel] at this
  · intro h s; exact weakAt_one_sub B p s (h s)

theorem nsq_wk (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (x : Fin 2 → ℂ) :
    nsq (wk p b *ᵥ x) = if b then p * Complex.normSq (x 0) + (1 - p) * Complex.normSq (x 1)
      else (1 - p) * Complex.normSq (x 0) + p * Complex.normSq (x 1) := by
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  cases b <;> simp [nsq, wk, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt hp0, Real.mul_self_sqrt h1]

theorem nsq_weak_branch (p : ℝ) (θ : ℂ) (hθ : ‖θ‖ = 1) (b : Bool)
    (x : Fin 2 → ℂ) : nsq ((D θ * wk p b) *ᵥ x) = nsq (wk p b *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, nsq_mulVec (D θ) (D_unitary θ hθ)]

/-- The branches of a weak reading leave, summed with their weights, exactly a vector's size. -/
theorem weak_nsq_sum (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (w : Fin m → ℝ) (θ : Fin m → ℂ)
    (b : Fin m → Bool) (hθ : ∀ j, ‖θ j‖ = 1) (h1 : ∑ j, (if b j then w j else 0) = 1)
    (h2 : ∑ j, (if b j then 0 else w j) = 1) (x : Fin 2 → ℂ) :
    ∑ j, w j * nsq ((D (θ j) * wk p (b j)) *ᵥ x) = nsq x := by
  have e : ∀ j, w j * nsq ((D (θ j) * wk p (b j)) *ᵥ x) =
      (if b j then w j else 0) * (p * Complex.normSq (x 0) + (1 - p) * Complex.normSq (x 1)) +
      (if b j then 0 else w j) * ((1 - p) * Complex.normSq (x 0) + p * Complex.normSq (x 1)) := by
    intro j
    rw [nsq_weak_branch p (θ j) (hθ j) (b j), nsq_wk p hp0 hp1]
    cases b j <;> simp
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h1, h2]
  simp only [nsq, Fin.sum_univ_two]
  ring

theorem form_finsum {ι : Type} (t : Finset ι) (X : ι → M2) (x : Fin 2 → ℂ) :
    form (∑ j ∈ t, X j) x = ∑ j ∈ t, form (X j) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [form]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add, ih]

/-- Sandwiched by a weak reading's branches, members nearer than δ give results nearer than δ. -/
theorem near_weak (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (θ : Fin m → ℂ) (b : Fin m → Bool) (hθ : ∀ j, ‖θ j‖ = 1) (h1 : ∑ j, (if b j then w j else 0) = 1)
    (h2 : ∑ j, (if b j then 0 else w j) = 1) (F G : Fin m → M2) (δ : ℝ)
    (h : ∀ j, Small δ (F j - G j)) :
    Small δ (∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * F j * (D (θ j) * wk p (b j))) -
      ∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * G j * (D (θ j) * wk p (b j)))) := fun x => by
  rw [← Finset.sum_sub_distrib]
  have e : ∀ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * F j * (D (θ j) * wk p (b j))) -
      ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * G j * (D (θ j) * wk p (b j))) =
      ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * (F j - G j) * (D (θ j) * wk p (b j))) := by
    intro j; rw [← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  simp_rw [e]
  rw [form_finsum]
  calc ‖∑ j, form (((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * (F j - G j) * (D (θ j) * wk p (b j)))) x‖
      ≤ ∑ j, ‖form (((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * (F j - G j) * (D (θ j) * wk p (b j)))) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, w j * (δ * nsq ((D (θ j) * wk p (b j)) *ᵥ x)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [form_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j), form_conj]
        exact mul_le_mul_of_nonneg_left (h j _) (hw j)
    _ = δ * nsq x := by
        rw [← weak_nsq_sum p hp0 hp1 w θ b hθ h1 h2 x, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_); ring

/-! ## 2. The tuples of a labelled tree's outcomes -/

section Trees

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-- A step of an available instrument, followed at each branch by a labelled tree, gives the sandwiched tuples. -/
theorem lstep_mem {k : ℕ} (s : S) (a : A s) (G : Fin (sem s a).n → (Fin k → M2))
    (hG : ∀ j, G j ∈ {X : Fin k → M2 | ∃ t : LTree A sem k ((sem s a).next j), (fun o => eff (yesAt o t)) = X}) :
    (fun o => ∑ j, ((sem s a).K j)ᴴ * G j o * (sem s a).K j) ∈
      {X : Fin k → M2 | ∃ t : LTree A sem k s, (fun o => eff (yesAt o t)) = X} := by
  choose t ht using hG
  refine ⟨LTree.step s a t, funext fun o => ?_⟩
  simp only [yesAt_step, eff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← ht j]

theorem leaf_tuple {k : ℕ} (s : S) (o : Fin k) :
    (fun o' => eff (yesAt o' (LTree.leaf (A := A) (sem := sem) s o))) = leafTup o := by
  funext o'
  by_cases h : o' = o
  · subst h; rw [yesAt_leaf_self]; simp [leafTup, eff]
  · rw [yesAt_leaf_other s o' o (Ne.symm h)]; simp [leafTup, eff, h]

theorem ltuple_PCf {k : ℕ} {s : S} {G : Fin k → M2}
    (hG : G ∈ {X : Fin k → M2 | ∃ t : LTree A sem k s, (fun o => eff (yesAt o t)) = X}) (o : Fin k) :
    PCf (G o) := by
  obtain ⟨t, rfl⟩ := hG
  exact eff_PCf (yesAt o t)

end Trees

/-! ## 3. Labelled trees of instruments of the four shapes meet the tuple laws -/

section TreeLaws

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-- If at every situation some available instrument has each of the three shapes, the labelled trees' tuples of
effects meet the tuple step laws, for every number of outcomes. -/
theorem labelled_trees_meet_the_tuple_step_laws (k : ℕ) (q : ℝ) (hq : 0 < q)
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
    Nonempty (TupStepLaws (fun s => {X : Fin k → M2 | ∃ t : LTree A sem k s, (fun o => eff (yesAt o t)) = X})) := by
  choose aT w u j0 hnext hw hws hu h0 h1 hfree hK using hT
  refine ⟨{ leaf_mem := fun s o => ⟨LTree.leaf s o, leaf_tuple s o⟩,
            bnd := fun s G hG o => small_of_PCf (ltuple_PCf hG o),
            turnAt := fun s => ?_, read := fun s => ?_, q := q, q_pos := hq, quarter := fun s => ?_ }⟩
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
      turn := fun G hG => by
        have h := lstep_mem s (aT s) G (fun j => by rw [hnext s j]; exact hG j)
        simp only [hK s] at h
        exact h }
  · obtain ⟨a, v, wR, pos, x, hv, hwR, hx, hp, hn, hKR⟩ := hR s
    refine ⟨v, (sem s a).n, wR, pos, x, (sem s a).next, hv, hwR, hx, hp, hn, fun G hG => ?_⟩
    have h := lstep_mem s a G hG
    have e : (fun o => ∑ j, ((sem s a).K j)ᴴ * G j o * (sem s a).K j) =
        (fun o => ∑ j, ((wR j * (form (G j o) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)) :=
      funext fun o => Finset.sum_congr rfl (fun j _ => hKR j (G j o) (ltuple_PCf (hG j) o))
    rwa [e] at h
  · obtain ⟨a, m, m', e, Q, wS, α, β, wM, Wm, hQ1, h00, h01, hwS, hwM, hqS, hsum, hα, hβ, hγ, hKS, hKM⟩ := hQ s
    refine ⟨Q, hQ1, h00, h01, m, wS, α, β, fun i => (sem s a).next (e.symm (Sum.inl i)), m', wM, Wm,
      fun i => (sem s a).next (e.symm (Sum.inr i)), hwS, hwM, hqS, hsum, hα, hβ, hγ, fun GS GM hGS hGM => ?_⟩
    set G : Fin (sem s a).n → (Fin k → M2) := fun j => Sum.elim GS GM (e j) with hGdef
    have hG : ∀ j, G j ∈ {X : Fin k → M2 | ∃ t : LTree A sem k ((sem s a).next j),
        (fun o => eff (yesAt o t)) = X} := by
      intro j
      rcases h : e j with i | i
      · have hj : j = e.symm (Sum.inl i) := by rw [← h, Equiv.symm_apply_apply]
        simp only [hGdef, h, Sum.elim_inl]
        rw [hj]; exact hGS i
      · have hj : j = e.symm (Sum.inr i) := by rw [← h, Equiv.symm_apply_apply]
        simp only [hGdef, h, Sum.elim_inr]
        rw [hj]; exact hGM i
    have h := lstep_mem s a G hG
    have e2 : (fun o => ∑ j, ((sem s a).K j)ᴴ * G j o * (sem s a).K j) =
        (fun o => ∑ i, ((wS i : ℝ) : ℂ) • ((D (α i) * Q * D (β i))ᴴ * GS i o * (D (α i) * Q * D (β i))) +
          ∑ i, ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * GM i o * Wm i)) := by
      funext o
      rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hGdef, Equiv.apply_symm_apply, Sum.elim_inl]
        exact hKS i (GS i o)
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hGdef, Equiv.apply_symm_apply, Sum.elim_inr]
        exact hKM i (GM i o)
    rwa [e2] at h

/-- If at every situation some available instrument is a weak reading of strength `p` along the third axis, the
labelled trees' tuples meet the weak law of strength `p`. -/
theorem labelled_trees_meet_the_weak_law (k : ℕ) (p : ℝ)
    (hW : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (θ : Fin (sem s a).n → ℂ) (b : Fin (sem s a).n → Bool),
      (∀ j, 0 ≤ w j) ∧ (∀ j, ‖θ j‖ = 1) ∧
      ∑ j, (if b j then w j else 0) = 1 ∧ ∑ j, (if b j then 0 else w j) = 1 ∧
      ∀ j F, ((sem s a).K j)ᴴ * F * (sem s a).K j =
        ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * F * (D (θ j) * wk p (b j)))) :
    HasWeak (fun s => {X : Fin k → M2 | ∃ t : LTree A sem k s, (fun o => eff (yesAt o t)) = X}) p := by
  intro s
  obtain ⟨a, w, θ, b, hw, hθ, h1, h2, hK⟩ := hW s
  refine ⟨(sem s a).n, w, θ, b, (sem s a).next, hw, hθ, h1, h2, fun G hG => ?_⟩
  have h := lstep_mem s a G hG
  have e : (fun o => ∑ j, ((sem s a).K j)ᴴ * G j o * (sem s a).K j) =
      (fun o => ∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * G j o * (D (θ j) * wk p (b j)))) :=
    funext fun o => Finset.sum_congr rfl (fun j _ => hK j (G j o))
  rwa [e] at h

end TreeLaws

/-! ## 4. The tuples a family comes near meet the laws with closure, and keep its weak law -/

section Approached

variable {S : Type} {k : ℕ}

theorem tup_approached_bnd {R : S → Set (Fin k → M2)} (L : TupStepLaws R) (s : S) (E : Fin k → M2)
    (hE : E ∈ TupApproached R s) (o : Fin k) : Small 1 (E o) := fun x => by
  rw [one_mul]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hn := nsq_nonneg x
  obtain ⟨G, hG, hGs⟩ := hE (ε / (nsq x + 1)) (by positivity)
  have h1 := L.bnd s G hG o x
  have h2 := hGs o x
  have e : form (E o) x = form (G o) x - form (G o - E o) x := by rw [form_sub]; ring
  have h3 : ε / (nsq x + 1) * nsq x ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  calc ‖form (E o) x‖ ≤ ‖form (G o) x‖ + ‖form (G o - E o) x‖ := by rw [e]; exact norm_sub_le _ _
    _ ≤ 1 * nsq x + ε / (nsq x + 1) * nsq x := add_le_add h1 h2
    _ ≤ nsq x + ε := by linarith

/-- For a family meeting the tuple step laws, the tuples its members come near meet the laws with closure. -/
theorem tup_approached_laws {R : S → Set (Fin k → M2)} (L : TupStepLaws R) :
    Nonempty (TupLaws (TupApproached R)) := by
  refine ⟨{ leaf_mem := ?_, bnd := tup_approached_bnd L, turnAt := ?_, read := ?_, q := L.q, q_pos := L.q_pos,
            quarter := ?_, closed := ?_ }⟩
  · intro s o δ hδ
    exact ⟨leafTup o, L.leaf_mem s o, fun o' => by rw [sub_self]; exact small_zero δ hδ.le⟩
  · intro s
    have T := L.turnAt s
    exact {
      n := T.n
      w := T.w
      u := T.u
      w_nonneg := T.w_nonneg
      w_sum := T.w_sum
      u_unit := T.u_unit
      j0 := T.j0
      w0_pos := T.w0_pos
      w0_lt := T.w0_lt
      u0_free := T.u0_free
      turn := fun G hG δ hδ => by
        choose G' hG'R hG's using fun j => hG j δ hδ
        refine ⟨_, T.turn G' hG'R, fun o => ?_⟩
        have := near_mix T.n T.w T.w_nonneg (fun j => D (T.u j)) (fun j => D_unitary _ (T.u_unit j))
          (fun j => G' j o) (fun j => G j o) δ (fun j => hG's j o)
        rwa [← Finset.sum_mul, T.w_sum, one_mul] at this }
  · intro s
    obtain ⟨v, n, wR, pos, x, t, hv, hwR, hx, hp, hn, hR⟩ := L.read s
    refine ⟨v, n, wR, pos, x, t, hv, hwR, hx, hp, hn, fun G hG δ hδ => ?_⟩
    choose G' hG'R hG's using fun j => hG j (δ / 2) (by linarith)
    refine ⟨_, hR G' hG'R, fun o => ?_⟩
    have hsum2 : ∑ j, wR j = 2 := by
      have e : ∀ j, wR j = (if pos j then wR j else 0) + (if pos j then 0 else wR j) := by
        intro j; split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, hp, hn]; norm_num
    have hdj : ∀ j, |wR j * (form (G' j o) (x j)).re - wR j * (form (G j o) (x j)).re| ≤ wR j * (δ / 2) := by
      intro j
      rw [← mul_sub, abs_mul, abs_of_nonneg (hwR j), ← Complex.sub_re, ← form_sub]
      apply mul_le_mul_of_nonneg_left _ (hwR j)
      calc |(form (G' j o - G j o) (x j)).re| ≤ ‖form (G' j o - G j o) (x j)‖ := Complex.abs_re_le_norm _
        _ ≤ δ / 2 * nsq (x j) := hG's j o (x j)
        _ = δ / 2 := by rw [hx j, mul_one]
    have e : (∑ j, ((wR j * (form (G' j o) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)) -
        ∑ j, ((wR j * (form (G j o) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v) =
        ∑ j, ((wR j * (form (G' j o) (x j)).re - wR j * (form (G j o) (x j)).re : ℝ) : ℂ) •
          Py (if pos j then v else -v) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← sub_smul]; push_cast; rfl
    show Small δ ((∑ j, ((wR j * (form (G' j o) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)) -
        ∑ j, ((wR j * (form (G j o) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v))
    rw [e]
    have hs := small_finsum Finset.univ
      (fun j => |wR j * (form (G' j o) (x j)).re - wR j * (form (G j o) (x j)).re| * 1) _
      (fun j _ => small_smul_abs _ (small_Py (if pos j then v else -v) (by split_ifs <;> simp [hv])))
    refine small_mono hs ?_
    calc ∑ j, |wR j * (form (G' j o) (x j)).re - wR j * (form (G j o) (x j)).re| * 1 ≤ ∑ j, wR j * (δ / 2) :=
          Finset.sum_le_sum (fun j _ => by rw [mul_one]; exact hdj j)
      _ = δ := by rw [← Finset.sum_mul, hsum2]; ring
  · intro s
    obtain ⟨Q, hQ, h00, h01, m, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hcomb⟩ := L.quarter s
    refine ⟨Q, hQ, h00, h01, m, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hq, hsum, hα, hβ, hγ,
      fun GS GM hGS hGM δ hδ => ?_⟩
    choose GS' hGS'R hGS's using fun j => hGS j δ hδ
    choose GM' hGM'R hGM's using fun j => hGM j δ hδ
    refine ⟨_, hcomb GS' GM' hGS'R hGM'R, fun o => ?_⟩
    have h1 := near_mix m wS hwS (fun j => D (α j) * Q * D (β j))
      (fun j => unitary_DQD _ _ _ (D_unitary _ (hα j)) hQ (D_unitary _ (sign_unit _ (hβ j))))
      (fun j => GS' j o) (fun j => GS j o) δ (fun j => hGS's j o)
    have h2 := near_mix m' wM hwM (fun j => Wm j) (fun j => hγ j) (fun j => GM' j o) (fun j => GM j o) δ
      (fun j => hGM's j o)
    have h3 := small_add h1 h2
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum, one_mul] at h3
    have e : ∀ a b c d : M2, a + b - (c + d) = (a - c) + (b - d) := fun a b c d => by abel
    show Small δ ((∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q * D (β j))ᴴ * GS' j o * (D (α j) * Q * D (β j))) +
        ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * GM' j o * Wm j)) -
      (∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q * D (β j))ᴴ * GS j o * (D (α j) * Q * D (β j))) +
        ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * GM j o * Wm j)))
    rw [e]; exact h3
  · intro s E h δ hδ
    obtain ⟨G, hG, hGE⟩ := h (δ / 2) (by linarith)
    obtain ⟨G', hG'R, hG'G⟩ := hG (δ / 2) (by linarith)
    refine ⟨G', hG'R, fun o => ?_⟩
    have := small_trans (hG'G o) (hGE o)
    rwa [add_halves] at this

/-- For a family meeting a weak law of strength `p` between nought and one, the tuples its members come near meet it
too. -/
theorem tup_approached_weak (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : S → Set (Fin k → M2)} (hW : HasWeak R p) :
    HasWeak (TupApproached R) p := by
  intro s
  obtain ⟨m, w, θ, b, t, hw, hθ, h1, h2, hG⟩ := hW s
  refine ⟨m, w, θ, b, t, hw, hθ, h1, h2, fun G hGa δ hδ => ?_⟩
  choose G' hG'R hG's using fun j => hGa j δ hδ
  exact ⟨_, hG G' hG'R, fun o => near_weak p hp0 hp1 w hw θ b hθ h1 h2 (fun j => G' j o) (fun j => G j o) δ
    (fun j => hG's j o)⟩

end Approached

/-! ## 5. For labelled trees -/

/-- With instruments of the four shapes available, the tuples that labelled trees come near meet the tuple laws with
closure and the weak law of strength `p`, for every number of outcomes. -/
theorem labelled_trees_approach_a_family_meeting_the_tuple_laws_and_the_weak_law {S : Type} {A : S → Type}
    {sem : ∀ s, A s → Inst S} (k : ℕ) (q : ℝ) (hq : 0 < q) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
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
        ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * F * (D (θ j) * wk p (b j)))) :
    Nonempty (TupLaws (TupApproached (fun s => {X : Fin k → M2 | ∃ t : LTree A sem k s,
        (fun o => eff (yesAt o t)) = X}))) ∧
      HasWeak (TupApproached (fun s => {X : Fin k → M2 | ∃ t : LTree A sem k s,
        (fun o => eff (yesAt o t)) = X})) p := by
  obtain ⟨L⟩ := labelled_trees_meet_the_tuple_step_laws k q hq hT hR hQ
  exact ⟨tup_approached_laws L, tup_approached_weak p hp0 hp1 (labelled_trees_meet_the_weak_law k p hW)⟩

end APFSib.Tuple
