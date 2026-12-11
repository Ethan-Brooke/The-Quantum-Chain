/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 333, 2026-12-01; not gated, not reviewed)
name: APFOne_the_assembly_on_rank_four_needs_only_the_read_worlds_measurement_clause_a_read_measurement_is_one_of_the_held_world_and_labelled_trees_near_a_measurement_give_the_clause
title: The assembly on rank four needs only the read world's measurement clause; a read measurement is one of the
 held world with the same effects; and labelled trees near a measurement give the clause, between the helpers' start
 or on all four numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 12:58 Pacific: "proceed". This seat's MSG of 12:57, section 4:
 item 8's statement, written against the assembly on rank four (rows 216 and 217). Row 217 (pass 319:
 APFAssembly.from_the_mark_to_the_far_end_as_ruled_on_rank_four_for_the_one_worlds_joint). Sib's row 218 (the
 effect clause on rank four, read and held), her held world and heldOf (APFSib.PrepProg, APFSib.HoldWorld), her
 leafK_at (APFSib.HeldOfThm), her labelled trees (joint_effect_of_a_labelled_tree) and helpersIn_iso. Sib's NOTE of
 13:22, section 4: the stage's full effects are to be near F beside 1, entry by entry on all four numbers.
status: PROVED, from the files named; the last two theorems are conditional on item 7, in the two forms named.
statement: in words.
 1. (heldOf_leaves) A tree of the read world and the same tree in the held world have their leaves in one
    correspondence, with the same leaf maps.
 2. (held_effect_of_read) So the held tree's joint effect, at the leaves that correspond, is the read tree's.
 3. (held_measurement_clause_of_read) The measurement clause on rank four for the read world's joint fragment at s0
    gives it for the held world's: each measurement is carried leaf by leaf.
 4. (measurement_clause_of_labelled_trees) Labelled trees whose full effects, between the helpers' start, come
    near every measurement give the read world's measurement clause.
 5. (kronF_helpersIn, sum_norm_helpersIn, between_the_helpers_start) A map on the four numbers at most e from F
    beside 1, entry by entry, is at most 4e from F between the helpers' start.
 6. (measurement_clause_of_trees_near_on_all_four_numbers) So labelled trees whose full effects come near each
    measurement's member beside 1, entry by entry on all four numbers, give the read world's measurement clause.
 7. (the_assembly_on_rank_four_given_the_read_worlds_measurement_clause) For every sem whose four instruments are
    the one world's, at every s0 whose carriers share a parity, under the one world's rule of meeting: given the
    read world's measurement clause, the joint fragment meets the far end as ruled, read and held. Row 218 gives
    the effect clause for both, and item 3 the held world's measurement clause.
 8. (the_assembly_on_rank_four_given_trees_near_every_measurement_on_all_four_numbers) The same, given item 6's
    hypothesis.
note: It is item 8 with item 7 named as its one hypothesis, in two forms: between the helpers' start (item 4) and
 on all four numbers (item 6). The second is the form Sib's plan for the stage gives. What is left is item 7. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a probability.
-/
import Theorems.Thm_APFAssembly_from_the_mark_to_the_far_end_as_ruled_on_rank_four_for_the_one_worlds_joint_where_the_carriers_share_a_parity_with_the_effect_and_measurement_clauses_named
import Theorems.Thm_APFSib_for_the_one_world_where_the_carriers_share_a_parity_every_positive_contraction_on_rank_four_is_near_an_effect_of_the_joint_with_meetings_read_and_with_meetings_held_or_read
import Theorems.Thm_APFSib_every_gate_tree_of_the_read_world_is_one_of_the_held_world_so_for_the_one_world_given_the_prep_the_held_worlds_joint_fragment_meets_KProcessUnitary
import Theorems.Thm_APFSib_a_labelled_trees_effect_on_the_joint_is_its_full_effect_between_the_helpers_start_a_graft_sums_the_follow_ons_over_the_first_trees_leaves_and_a_yes_no_tree_runs_on_one_number

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Parity
  APFSib.JointBridge APFSib.JointFrag APFSib.JointFragH APFSib.ResRetry APFSib.ResWorld APFSib.PrepProg APFSib.HoldWorld
  APFSib.CZResource

namespace APFOne.AssemblyEightThm

section Embedding

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

theorem heldOf_leaves {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) :
    ∃ e : Fin (leafNM (heldOf t)) ≃ Fin (leafNM t), ∀ l, leafKM (heldOf t) l = leafKM t (e l) := by
  induction t with
  | done s => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | step s b child ih =>
    choose e he using ih
    refine ⟨(finSigmaFinEquiv (n := fun j => leafNM (heldOf (child j)))).symm.trans
      ((Equiv.sigmaCongrRight e).trans (finSigmaFinEquiv (n := fun j => leafNM (child j)))), fun l => ?_⟩
    have key : ∀ x : (Σ j, Fin (leafNM (heldOf (child j)))),
        leafKM (TreeM.step (B := JAct4H A meets) (isem := jsem4H sem meets) s (Sum.inl b)
          (fun j => heldOf (child j))) (finSigmaFinEquiv x) =
        leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨x.1, e x.1 x.2⟩) := by
      rintro ⟨j, l'⟩
      have h1 := APFSib.HeldOfThm.leafK_at (isem := jsem4H sem meets) s (Sum.inl b) (fun j => heldOf (child j)) j l'
      have h2 := APFSib.HeldOfThm.leafK_at (isem := jsem4 sem meets) s b child j (e j l')
      exact h1.trans ((congrArg (· * (jsem4 sem meets s b).K j) (he j l')).trans h2.symm)
    obtain ⟨x, rfl⟩ : ∃ x : (Σ j, Fin (leafNM (heldOf (child j)))),
        (finSigmaFinEquiv (n := fun j => leafNM (heldOf (child j)))) x = l :=
      ⟨_, Equiv.apply_symm_apply _ l⟩
    show leafKM (TreeM.step (B := JAct4H A meets) (isem := jsem4H sem meets) s (Sum.inl b)
        (fun j => heldOf (child j))) (finSigmaFinEquiv x) =
      leafKM (TreeM.step s b child) (finSigmaFinEquiv ((Equiv.sigmaCongrRight e)
        ((finSigmaFinEquiv (n := fun j => leafNM (heldOf (child j)))).symm (finSigmaFinEquiv x))))
    rw [Equiv.symm_apply_apply]
    exact key x

theorem held_effect_of_read {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (e : Fin (leafNM (heldOf t)) ≃ Fin (leafNM t)) (he : ∀ l, leafKM (heldOf t) l = leafKM t (e l))
    (yes : Fin (leafNM t) → Bool) :
    jointEffOpH (heldOf t) (fun l => yes (e l)) = jointEffOp t yes := by
  unfold jointEffOpH jointEffOp carrierK4H carrierK4
  refine Fintype.sum_equiv (e.prodCongr (Equiv.refl _)) _ _ (fun q => ?_)
  simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_fst, Prod.map_snd, he]

theorem held_measurement_clause_of_read (s0 : Fin 4 → S)
    (hM : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragment sem meets s0).Ms) (σ : (jointFragment sem meets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOp ((jointFragment sem meets s0).effectOf m o).1
            ((jointFragment sem meets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
          (Es (σ o))) :
    ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragmentH sem meets s0).Ms) (σ : (jointFragmentH sem meets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOpH ((jointFragmentH sem meets s0).effectOf m o).1
            ((jointFragmentH sem meets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
          (Es (σ o)) := by
  intro k Es hEs hsum ε hε
  obtain ⟨⟨k', t, lab⟩, σ, hσ⟩ := hM k Es hEs hsum ε hε
  obtain ⟨e, he⟩ := heldOf_leaves t
  refine ⟨⟨k', heldOf t, fun l => lab (e l)⟩, σ, fun o => ?_⟩
  have h := hσ o
  have heq := held_effect_of_read t e he (fun l => decide (lab l = (show Fin k' from o)))
  exact heq ▸ h

theorem measurement_clause_of_labelled_trees (s0 : Fin 4 → S)
    (hT : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ T : APFSib.LabelTree.LTreeM (JAct4 A meets) (jsem4 sem meets) k s0, ∀ o,
        APFTarget.Near ε (Matrix.of fun k' l =>
          (helpersInᴴ * APFSib.LabelTree.fullEff T o * helpersIn) (corners.symm k') (corners.symm l)) (Es o)) :
    ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragment sem meets s0).Ms) (σ : (jointFragment sem meets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOp ((jointFragment sem meets s0).effectOf m o).1
            ((jointFragment sem meets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
          (Es (σ o)) := by
  intro k Es hEs hsum ε hε
  obtain ⟨T, hT'⟩ := hT k Es hEs hsum ε hε
  refine ⟨⟨k, APFSib.LabelTree.bare T, APFSib.LabelTree.labelOf T⟩, Equiv.refl _, fun o => ?_⟩
  have heq := APFSib.LabelTreeThm.joint_effect_of_a_labelled_tree T o
  exact heq ▸ hT' o

end Embedding
section AllFour

theorem kronF_helpersIn (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    APFTarget.kron F (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * helpersIn = helpersIn * F := by
  ext p c
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (c, p.2), Finset.sum_eq_single p.1]
  · simp [APFTarget.kron, helpersIn, resIn, mul_comm]
  · intro y _ hy
    have : ¬ (p.1 = y) := fun e => hy e.symm
    simp [helpersIn, resIn, this]
  · simp
  · intro q _ hq
    by_cases h1 : q.1 = c
    · have h2 : ¬ (p.2 = q.2) := fun e => hq (Prod.ext h1 e.symm)
      simp [APFTarget.kron, h2]
    · simp [helpersIn, resIn, h1]
  · simp

theorem sum_norm_helpersIn (c : Fin 2 × Fin 2) : ∑ p : W4, ‖helpersIn p c‖ = 2 := by
  simp only [helpersIn, resIn, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp; norm_num
  · intro y _ hy
    simp [hy]
  · simp

theorem between_the_helpers_start (M : Matrix W4 W4 ℂ) (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (e : ℝ)
    (h : ∀ p q, ‖(M - APFTarget.kron F (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) p q‖ ≤ e)
    (c c' : Fin 2 × Fin 2) :
    ‖(helpersInᴴ * M * helpersIn - F) c c'‖ ≤ 4 * e := by
  have hF : helpersInᴴ * APFTarget.kron F (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * helpersIn = F := by
    rw [Matrix.mul_assoc, kronF_helpersIn, ← Matrix.mul_assoc, APFSib.ResWorldThm.helpersIn_iso, Matrix.one_mul]
  rw [← hF, ← Matrix.sub_mul, ← Matrix.mul_sub]
  set D := M - APFTarget.kron F (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) with hD
  have he : 0 ≤ e := (norm_nonneg _).trans (h 0 0)
  rw [Matrix.mul_apply]
  calc ‖∑ q, (helpersInᴴ * D) c q * helpersIn q c'‖
      ≤ ∑ q, ‖(helpersInᴴ * D) c q‖ * ‖helpersIn q c'‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl (fun q _ => norm_mul _ _)
    _ ≤ ∑ q, (2 * e) * ‖helpersIn q c'‖ := by
        refine Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [Matrix.mul_apply]
        calc ‖∑ p, helpersInᴴ c p * D p q‖ ≤ ∑ p, ‖helpersIn p c‖ * e := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
              rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
              exact mul_le_mul_of_nonneg_left (h p q) (norm_nonneg _)
          _ = 2 * e := by rw [← Finset.sum_mul, sum_norm_helpersIn]
    _ = 4 * e := by rw [← Finset.mul_sum, sum_norm_helpersIn]; ring

end AllFour


section FromAllFour

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

theorem measurement_clause_of_trees_near_on_all_four_numbers (s0 : Fin 4 → S)
    (hT : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ T : APFSib.LabelTree.LTreeM (JAct4 A meets) (jsem4 sem meets) k s0, ∀ o (p q : W4),
        ‖(APFSib.LabelTree.fullEff T o -
          APFTarget.kron (Matrix.of fun c c' => Es o (corners c) (corners c'))
            (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) p q‖ ≤ ε) :
    ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragment sem meets s0).Ms) (σ : (jointFragment sem meets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOp ((jointFragment sem meets s0).effectOf m o).1
            ((jointFragment sem meets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
          (Es (σ o)) := by
  refine measurement_clause_of_labelled_trees s0 (fun k Es hEs hsum ε hε => ?_)
  obtain ⟨T, hT'⟩ := hT k Es hEs hsum (ε / 8) (by positivity)
  refine ⟨T, fun o i j => ?_⟩
  have hb := between_the_helpers_start (APFSib.LabelTree.fullEff T o)
    (Matrix.of fun c c' => Es o (corners c) (corners c')) (ε / 8) (hT' o) (corners.symm i) (corners.symm j)
  rw [Matrix.sub_apply, Matrix.of_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
  simp only [Matrix.of_apply]
  have hlt : ‖(helpersInᴴ * APFSib.LabelTree.fullEff T o * helpersIn) (corners.symm i) (corners.symm j) -
      Es o i j‖ < ε := by linarith
  refine ⟨?_, ?_⟩
  · exact (Complex.abs_re_le_norm _).trans_lt hlt
  · exact (Complex.abs_im_le_norm _).trans_lt hlt

end FromAllFour

theorem the_assembly_on_rank_four_given_the_read_worlds_measurement_clause
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (hM : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragment sem oneWorldMeets s0).Ms) (σ : (jointFragment sem oneWorldMeets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOp ((jointFragment sem oneWorldMeets s0).effectOf m o).1
            ((jointFragment sem oneWorldMeets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
          (Es (σ o))) :
    APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) ∧
      APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0) (jointProcsH sem oneWorldMeets s0) := by
  obtain ⟨-, -, h⟩ := APFAssembly.from_the_mark_to_the_far_end_as_ruled_on_rank_four_for_the_one_worlds_joint
  obtain ⟨hE, hEH⟩ :=
    APFSib.OneWorldEffThm.for_the_one_world_the_effect_clause_holds_on_rank_four_with_meetings_read_and_with_meetings_held_or_read
      sem h0 h1 h2 s0 hs0
  exact ⟨(h sem h0 h1 h2 h3 s0 hs0).1 hE hM,
    (h sem h0 h1 h2 h3 s0 hs0).2 hEH (held_measurement_clause_of_read s0 hM)⟩

theorem the_assembly_on_rank_four_given_trees_near_every_measurement_on_all_four_numbers
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (hT : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ T : APFSib.LabelTree.LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) k s0,
        ∀ o (p q : W4),
        ‖(APFSib.LabelTree.fullEff T o -
          APFTarget.kron (Matrix.of fun c c' => Es o (corners c) (corners c'))
            (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) p q‖ ≤ ε) :
    APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) ∧
      APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0) (jointProcsH sem oneWorldMeets s0) :=
  the_assembly_on_rank_four_given_the_read_worlds_measurement_clause sem h0 h1 h2 h3 s0 hs0
    (measurement_clause_of_trees_near_on_all_four_numbers s0 hT)

end APFOne.AssemblyEightThm
