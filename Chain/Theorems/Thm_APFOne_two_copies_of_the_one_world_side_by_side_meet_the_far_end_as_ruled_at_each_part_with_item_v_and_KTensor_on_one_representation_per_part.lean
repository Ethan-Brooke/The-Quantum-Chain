/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 306, 2026-11-30; not gated, not reviewed)
name: APFOne_two_copies_of_the_one_world_side_by_side_meet_the_far_end_as_ruled_at_each_part_with_item_v_and_KTensor_on_one_representation_per_part
title: Two copies of the one world side by side, each a carrier with its own partner, meet the far end as ruled at
 each part, with item (v) and KTensor, on one representation per part
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 07:09 Pacific: "Consult the physics - answer is obvious", read by Sib
 (NOTE of 07:24) as: every carrier brings its own partner, so a composite is two pairs side by side; that reading is
 hers and the author may correct it. The author, 06:42: "Yes" (RULING of 06:45, processes). Sib's two-pairs files
 (row 176: twoPairs, two_pairs_have_a_composite_representation, the_labelled_trees_representation_meets_the_closure_
 reading). This seat's rows 173 and 174 (pass 304: ad_of_sandwich, quarterRaw_chan_shape, the Gaussian maps; pass 305:
 treeProcs, rhoOf_mixAct, act_leaves, leaves_sum_one, small_rhoOf, the Gaussian form, the world's forms).
status: PROVED, from the files named; the last theorem has no hypothesis beyond the supplied reading of Sib's Def,
 that two pairs which do not meet run each on its own carrier's factor.
statement: in words.
 1. (the_labelled_trees_representation_meets_item_vi_and_the_unitary_closure) Row 171's representation of the labelled
    trees at s0, written out field by field, meets item (vi) and KProcessUnitary with the process trees at s0 as its
    processes. The instruments' turn and quarter turn must have the channel shapes, and every branch map must be a
    rational-sized scalar times a Gaussian matrix.
 2. (two_pairs_of_the_shapes_meet_the_far_end_as_ruled_at_each_part_with_KTensor) For instruments of the four shapes so
    formed:
    - at every s0 the fragment of labelled trees, with the process trees, meets StrongTargetAsRuled;
    - for any s1 and s2, two pairs side by side have a composite representation with KTensor. Its parts are of rank
      two, and each meets item (vi), KSaturationClosure and KProcessUnitary, with its own process trees.
 3. (two_copies_of_the_one_world_meet_the_far_end_as_ruled_at_each_part_with_item_v_and_KTensor) There are instruments
    at every situation whose operators and next situations are exactly the world's clean gadget, x-reading, quarter
    word and weak gadget. For them, 2 holds with no hypothesis.
note: The joint fragment's own saturation on rank four is not claimed; nothing makes the two pairs meet. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a probability.
-/
import Theorems.Thm_APFOne_a_process_tree_acts_on_a_mixture_through_the_operators_along_its_leaves_and_at_every_situation_the_one_world_meets_the_far_end_as_ruled
import Theorems.Thm_APFSib_two_pairs_side_by_side_each_a_carrier_with_its_own_partner_have_a_composite_representation_with_a_unitary_isometry_whose_parts_meet_the_closure_reading

set_option autoImplicit false
open Matrix APFSib.Steering APFSib.Fragment APFProc.Channels APFProc.Trees APFBridge APFPaper6.TurnRule3
open APFOne.TreeMix APFOne.TreeMixThm APFSib.Measure APFSib.Tuple

namespace APFOne.TwoCopies

section Shapes

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-- Row 171's representation of the labelled trees at s0, written out, meets item (vi) and the unitary closure with
the process trees as processes. -/
theorem the_labelled_trees_representation_meets_item_vi_and_the_unitary_closure (q : ℝ) (hq : 0 < q)
    (hTc : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (u : Fin (sem s a).n → ℂ) (j0 : Fin (sem s a).n),
      (∀ j, (sem s a).next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j ρ, ad ((sem s a).K j) ρ = ((w j : ℝ) : ℂ) • ad (D (u j)) ρ)
    (hQc : ∀ s, ∃ (a : A s) (m m' : ℕ) (e : Fin (sem s a).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i, P i = D (γ i) ∨ P i = swapSides * D (γ i)) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inl i))) ρ = ((wS i : ℝ) : ℂ) • ad (D (α i) * Q * D (β i)) ρ) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inr i))) ρ = ((wM i : ℝ) : ℂ) • ad (P i) ρ))
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (s0 : S) :
    APFTarget.ProcessRep 
        ({ n := 2, ρ := APFBridge.rhoOf, e := eff,
           effects_pos := fun t => APFSib.Join.posContraction_eff t,
           states_density := APFBridge.states_density,
           meas_sum := fun m => eff_yesAt_sum m.2,
           weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t } :
          APFTarget.SoundRep (ltreeFragment A sem s0))
         (treeProcs s0) ∧
    APFTarget.KProcessUnitary 
        ({ n := 2, ρ := APFBridge.rhoOf, e := eff,
           effects_pos := fun t => APFSib.Join.posContraction_eff t,
           states_density := APFBridge.states_density,
           meas_sum := fun m => eff_yesAt_sum m.2,
           weight_trace := fun σ t => APFSib.Join.mixWeight_trace σ t } :
          APFTarget.SoundRep (ltreeFragment A sem s0))
         (treeProcs s0) := by
  have hct : ∀ M : M2, APFTarget.ct M = Mᴴ := fun M => by ext i j; rfl
  have hrho : ∀ (t : PTree A sem s0) (σ : Mix), rhoOf (mixAct t σ) = APFProc.Trees.act t (rhoOf σ) := by
    intro t σ
    rw [rhoOf_mixAct t σ (fun v hv l => shares_of_gform _ (leafK_gform hG t l) v hv), act_leaves]
  refine ⟨?_, ?_⟩
  · intro (t : PTree A sem s0)
    refine ⟨leafN t, leafK t, ?_, fun (σ : Mix) => ?_⟩
    · simp only [hct]; exact leaves_sum_one t
    · show rhoOf (mixAct t σ) = ∑ l, leafK t l * rhoOf σ * APFTarget.ct (leafK t l)
      refine (hrho t σ).trans ?_
      rw [act_leaves]
      simp only [hct, ad]
  · intro Q hQ ε hε
    have hQ' : Qᴴ * Q = 1 := by rw [← hct]; exact hQ
    obtain ⟨t, ht⟩ := APFProc.Trees.every_unitary_is_approached_by_a_process_tree q hq hTc hQc s0 Q hQ' (ε / 4)
      (by linarith)
    refine ⟨t, fun (σ : Mix) i j => ?_⟩
    have h2 := small_entries (ht (rhoOf σ) (small_rhoOf σ)) i j
    have hgoal : (mixAct t σ : Mix) = (treeProcs s0).act t σ := rfl
    show |(rhoOf ((treeProcs s0).act t σ) i j - (Q * rhoOf σ * APFTarget.ct Q) i j).re| < ε ∧
      |(rhoOf ((treeProcs s0).act t σ) i j - (Q * rhoOf σ * APFTarget.ct Q) i j).im| < ε
    rw [← hgoal, hrho t σ, hct]
    rw [Matrix.sub_apply] at h2
    exact ⟨lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans h2) (by linarith),
      lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h2) (by linarith)⟩

/-- Two pairs of instruments of the shapes, side by side: a composite with KTensor, each of whose parts, of rank two,
meets item (vi), the closure reading and the unitary closure, with its own process trees as processes. -/
theorem two_pairs_of_the_shapes_meet_the_far_end_as_ruled_at_each_part_with_KTensor (q : ℝ) (hq : 0 < q)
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
    (hTc : ∀ s, ∃ (a : A s) (w : Fin (sem s a).n → ℝ) (u : Fin (sem s a).n → ℂ) (j0 : Fin (sem s a).n),
      (∀ j, (sem s a).next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j ρ, ad ((sem s a).K j) ρ = ((w j : ℝ) : ℂ) • ad (D (u j)) ρ)
    (hQc : ∀ s, ∃ (a : A s) (m m' : ℕ) (e : Fin (sem s a).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i, P i = D (γ i) ∨ P i = swapSides * D (γ i)) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inl i))) ρ = ((wS i : ℝ) : ℂ) • ad (D (α i) * Q * D (β i)) ρ) ∧
      (∀ i ρ, ad ((sem s a).K (e.symm (Sum.inr i))) ρ = ((wM i : ℝ) : ℂ) • ad (P i) ρ))
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)

 :
    (∀ s0 : S, APFTarget.StrongTargetAsRuled (ltreeFragment A sem s0) (treeProcs s0)) ∧
    ∀ s1 s2 : S, ∃ C : APFTarget.CompositeRep (APFSib.TwoPairs.twoPairs A sem s1 A sem s2),
      APFTarget.KTensor C ∧ C.RA.n = 2 ∧ C.RB.n = 2 ∧
      (APFTarget.ProcessRep C.RA (treeProcs s1) ∧ APFTarget.KSaturationClosure C.RA ∧
        APFTarget.KProcessUnitary C.RA (treeProcs s1)) ∧
      (APFTarget.ProcessRep C.RB (treeProcs s2) ∧ APFTarget.KSaturationClosure C.RB ∧
        APFTarget.KProcessUnitary C.RB (treeProcs s2)) := by
  have parts : ∀ s1 s2 : S, ∃ C : APFTarget.CompositeRep (APFSib.TwoPairs.twoPairs A sem s1 A sem s2),
      APFTarget.KTensor C ∧ C.RA.n = 2 ∧ C.RB.n = 2 ∧
      (APFTarget.ProcessRep C.RA (treeProcs s1) ∧ APFTarget.KSaturationClosure C.RA ∧
        APFTarget.KProcessUnitary C.RA (treeProcs s1)) ∧
      (APFTarget.ProcessRep C.RB (treeProcs s2) ∧ APFTarget.KSaturationClosure C.RB ∧
        APFTarget.KProcessUnitary C.RB (treeProcs s2)) := by
    intro s1 s2
    obtain ⟨C, hA, hB, hK⟩ := APFSib.TwoPairs.two_pairs_have_a_composite_representation (A1 := A) (sem1 := sem)
      (A2 := A) (sem2 := sem) (s1 := s1) (s2 := s2)
    have p1 := the_labelled_trees_representation_meets_item_vi_and_the_unitary_closure q hq hTc hQc hG s1
    have p2 := the_labelled_trees_representation_meets_item_vi_and_the_unitary_closure q hq hTc hQc hG s2
    have c1 := APFSib.TwoPairs.the_labelled_trees_representation_meets_the_closure_reading q hq hT hR hQ hW s1
    have c2 := APFSib.TwoPairs.the_labelled_trees_representation_meets_the_closure_reading q hq hT hR hQ hW s2
    refine ⟨C, hK, by rw [hA], by rw [hB], ?_, ?_⟩
    · rw [hA]; exact ⟨p1.1, c1, p1.2⟩
    · rw [hB]; exact ⟨p2.1, c2, p2.2⟩
  refine ⟨fun s0 => ?_, parts⟩
  obtain ⟨C, -, -, -, ⟨h1, h2, h3⟩, -⟩ := parts s0 s0
  exact ⟨C.RA, h1, h2, h3⟩

end Shapes

open APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord APFOne.QuarterRaw
  APFSib.WeakGadget APFOne.WorldProc APFSib.WorldClosure

/-- Two copies of the one world side by side, each a carrier with its own partner. There are instruments at every
situation whose operators and next situations are exactly the world's clean gadget, x-reading, quarter word and weak
gadget. At every situation s0 the fragment of their labelled trees, with the process trees as processes, meets the far
end as ruled. And for any two situations s01 and s02, the two copies have a composite with KTensor, each of whose
parts, of rank two, meets item (vi), the closure reading and the unitary closure. -/
theorem two_copies_of_the_one_world_meet_the_far_end_as_ruled_at_each_part_with_item_v_and_KTensor :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s) ∧
      (∀ s0 : Sit, APFTarget.StrongTargetAsRuled (ltreeFragment (fun _ => Fin 4) sem s0) (treeProcs s0)) ∧
      ∀ s01 s02 : Sit,
        ∃ C : APFTarget.CompositeRep (APFSib.TwoPairs.twoPairs (fun _ => Fin 4) sem s01 (fun _ => Fin 4) sem s02),
          APFTarget.KTensor C ∧ C.RA.n = 2 ∧ C.RB.n = 2 ∧
          (APFTarget.ProcessRep C.RA (treeProcs s01) ∧ APFTarget.KSaturationClosure C.RA ∧
            APFTarget.KProcessUnitary C.RA (treeProcs s01)) ∧
          (APFTarget.ProcessRep C.RB (treeProcs s02) ∧ APFTarget.KSaturationClosure C.RB ∧
            APFTarget.KProcessUnitary C.RB (treeProcs s02)) := by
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
    fun s => (worldWeak_eq s).symm, ?_⟩

  refine two_pairs_of_the_shapes_meet_the_far_end_as_ruled_at_each_part_with_KTensor (2 / 3) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the turn

    intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
      hfree (normSq_scale _ (gTotal_pos s))
    exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · -- the reading
    intro s
    obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
    obtain ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩ := xread_reading_shape (s.2.1 + 1) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2
      (readCoin s.2.1 s.2.2) (scale 8) (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))
    exact ⟨1, v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩
  · -- the quarter turn
    intro s
    obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, h⟩ := quarterRaw_shape s
    exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, h⟩
  · -- the weak reading
    intro s
    obtain ⟨w', θ, b, h1, h2, h3, h4, h5⟩ := world_weak_has_the_weak_shape s
    exact ⟨3, w', θ, b, h1, h2, h3, h4, h5⟩
  · -- the turn, as channels
    intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
      hfree (normSq_scale _ (gTotal_pos s))
    exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, fun j ρ => ad_of_sandwich _ _ _ (h8 j) ρ⟩
  · -- the quarter turn, as channels
    intro s
    obtain ⟨m, m', e, Q, wS, α, β, wM, γ, P, h⟩ := quarterRaw_chan_shape s
    exact ⟨2, m, m', e, Q, wS, α, β, wM, γ, P, h⟩
  · -- the Gaussian form
    intro s a j
    fin_cases a
    · exact gadgetRaw_gform (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2
        (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s (scale_gTotal_rat s) j
    · exact xreadRaw_gform (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
        (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
        (fun q => (s.1, s.2.1 + 1, q)) ⟨1 / 8, by rw [normSq_scale' 8 (by norm_num)]; push_cast; ring⟩ j
    · exact quarterRaw_gform s j
    · exact gadgetRaw_gform (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2
        (weakCoin s.2.1 s.2.2) (scale (wTotal s)) s (scale_wTotal_rat s) j

end APFOne.TwoCopies
