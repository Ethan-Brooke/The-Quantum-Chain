/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_every_measurement_on_rank_four_so_the_joint_meets_the_far_end_as_ruled_with_meetings_read_and_held
title: For the one world, where the carriers share a parity, trees come near every measurement on rank four;
 so the joint meets the far end as ruled, with meetings read and with meetings held or read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 14:55 Pacific: "proceed, lets closet his out!", to this seat's line on the
 induction, the bridge and the clause in the builder's form at s0. This seat's rows 263 (the stage of two
 answers with a follow-on after the second; fullEff_leaf) and 264 (the step down of a family by one member).
 The builder's row 262 (pass 333: the_assembly_on_rank_four_given_trees_near_every_measurement_on_all_four_numbers,
 whose hypothesis item 2 of the one world's below is, word for word) and row 217 (pass 319: the one world's four
 instruments exist). Mathlib's positive semidefinite matrices (of_dotProduct_mulVec_nonneg, submatrix), its
 IsHermitian.im_star_dotProduct_mulVec_self, and the order on the complex numbers (Complex.nonneg_iff).
status: PROVED. Items 1 to 3 of matrices alone. Items 4 to 7 for every sem whose four instruments are the one
 world's, with the one world's rule of meeting, where the carriers share a parity. No hypothesis on CZ, on the
 effect clause or on the measurement clause is left.
statement: in words.
 1. (kr_apply, entry_le_sum, one_entry_le, kr_smul_entry_le, share_le, part_le) An entry of a map on the
    carriers is at most the total size of its entries; a real multiple d, not below nought, of a map, beside
    one, has entries at most d times that total; and two bounds on shares of ε.
 2. (posSemidef_of_target_pos) The target's Pos on Fin n (hermitian, with every form's real part at least
    nought) gives Mathlib's positive semidefinite.
 3. (a_family_on_rank_four_read_on_the_corners) A family of the target's positive contractions on Fin 4 that
    sums to one, read on the carriers' corners, is a family of positive semidefinite maps that sums to one.
 4. (the first of the one world's, by induction on the number of members) For every k, every family E of k
    positive semidefinite maps on the carriers that sums to one and every ε above nought, there are trees S of
    k labels from every situation such that from every s where the carriers share a parity, for every label o,
    S's full effect at o is at most ε from (E o) beside 1, entry by entry on all four numbers.
 5. (the second) At every s0 whose carriers share a parity: for every k, every family Es of k positive
    contractions on Fin 4 that sums to one and every ε above nought, there is a tree T of k labels from s0
    whose full effect at each label o is at most ε from (Es o read on the carriers' corners) beside 1, entry by
    entry on all four numbers. It is the hypothesis hT of the builder's row 262.
 6. (the third) So at every such s0 the joint fragment with meetings read, and the one with meetings held or
    read, each meet StrongTargetAsRuled: a sound representation of rank four with ProcessRep,
    KSaturationClosure and KProcessUnitary.
 7. (the last) The one world's four instruments exist; a start whose carriers share a parity exists; and for
    every sem with those instruments, at every s0 whose carriers share a parity, item 6 holds. It is row 217's
    statement with both of its clauses met, and with a start named so that it is not empty.
note: 4 goes so. No family has no members. One member is one, and a leaf has it. For m + 2 members: row 264
 steps the family down with a share δ of the first member passed to the second; the induction gives trees for
 the family of m + 1; and row 263's stage, with that unitary and those angles and those trees after its second
 answer, is near the family, but for the stage's own error, 65536 times the follow-on's, and δ times the first
 member. Each is asked at a third of ε. Items 6 and 7 are one call of the builder's row 262 and of his row
 217's second part; this seat did not write their statements. Limits that stay: only the one world's rule of
 meeting; only where the carriers share a parity; nearness entry by entry; no bound on a tree's size or on the
 number of readings; whatever StrongTargetAsRuled leaves as a named condition stays so. Not said: anything of
 a world but the one world; any other rank; that a weight is a probability. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any
 of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_a_stage_of_two_answers_with_a_follow_on_after_the_second_has_full_effects_near_its_turned_diagonal_pair_wherever_the_carriers_share_a_parity
import Theorems.Thm_APFSib_a_family_of_positive_maps_on_the_carriers_that_sums_to_one_steps_down_by_one_member_through_a_unitary_and_angles_with_the_first_member_shrunk_so_that_no_sine_is_nought
import Theorems.Thm_APFOne_the_assembly_on_rank_four_needs_only_the_read_worlds_measurement_clause_a_read_measurement_is_one_of_the_held_world_and_labelled_trees_near_a_measurement_give_the_clause

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.LabelTree
open scoped ComplexOrder

namespace APFSib.MeasureClauseThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "kr" => APFTarget.kron

section Matrices

theorem kr_apply (X : M4) (p q : W4) : (kr X (1 : M4)) p q = X p.1 q.1 * (1 : M4) p.2 q.2 := rfl

/-- An entry is at most the total size of the entries. -/
theorem entry_le_sum (X : M4) (a c : Fin 2 × Fin 2) : ‖X a c‖ ≤ ∑ a, ∑ b, ‖X a b‖ := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, ‖X a b‖)
    (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun b => ‖X a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)

theorem one_entry_le (a c : Fin 2 × Fin 2) : ‖(1 : M4) a c‖ ≤ 1 := by
  by_cases h : a = c
  · rw [h, Matrix.one_apply_eq, norm_one]
  · rw [Matrix.one_apply_ne h, norm_zero]
    exact zero_le_one

/-- A real multiple, not below nought, of a map on the carriers, beside one: each entry is at most the multiple
times the total size of the map's entries. -/
theorem kr_smul_entry_le (X : M4) (d : ℝ) (hd : 0 ≤ d) (p q : W4) :
    ‖(kr (((d : ℝ) : ℂ) • X) (1 : M4)) p q‖ ≤ d * ∑ a, ∑ b, ‖X a b‖ := by
  rw [kr_apply, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
  have h1 := entry_le_sum X p.1 q.1
  have h2 := one_entry_le p.2 q.2
  have hS : 0 ≤ ∑ a, ∑ b, ‖X a b‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc d * ‖X p.1 q.1‖ * ‖(1 : M4) p.2 q.2‖ ≤ d * (∑ a, ∑ b, ‖X a b‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hd) h2 (norm_nonneg _) (mul_nonneg hd hS)
    _ = d * ∑ a, ∑ b, ‖X a b‖ := mul_one _

theorem share_le (ε B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) : ε / (3 * (1 + B)) * B ≤ ε / 3 := by
  have h1 : B / (1 + B) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : ε / (3 * (1 + B)) * B = ε / 3 * (B / (1 + B)) := by
    rw [div_mul_eq_div_div]
    ring
  rw [h2]
  calc ε / 3 * (B / (1 + B)) ≤ ε / 3 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε / 3 := mul_one _

theorem part_le (ε B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) : ε / (3 * (1 + B)) ≤ ε / 3 := by
  rw [div_mul_eq_div_div]
  exact div_le_self (by positivity) (by linarith)

end Matrices

section Bridge

open APFSib.JointBridge

/-- **The target's Pos gives Mathlib's positive semidefinite.** -/
theorem posSemidef_of_target_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : APFTarget.Pos M) :
    M.PosSemidef := by
  have hH : M.IsHermitian := Matrix.IsHermitian.ext (fun i j => by rw [h.1 i j, star_star])
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => ?_)
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have e : star x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, star (x i) * M i j * x j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rw [e]
    exact h.2 x
  · exact (hH.im_star_dotProduct_mulVec_self x).symm

/-- **A family of positive contractions on rank four that sums to one, read on the carriers' corners,** is a
family of positive maps that sums to one. -/
theorem a_family_on_rank_four_read_on_the_corners {k : ℕ} (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ)
    (hEs : ∀ i, APFTarget.PosContraction (Es i)) (hsum : (∑ i, Es i) = 1) :
    (∀ o, ((Es o).submatrix corners corners).PosSemidef) ∧ ∑ o, (Es o).submatrix corners corners = 1 := by
  refine ⟨fun o => (posSemidef_of_target_pos _ (hEs o).1).submatrix corners, ?_⟩
  have h : ∑ o, (Es o).submatrix corners corners = (∑ o, Es o).submatrix corners corners := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [h, hsum, Matrix.submatrix_one_equiv]

end Bridge

section TheOneWorld

open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.JointBridge APFSib.JointFrag APFSib.JointFragH APFSib.PrepProg APFSib.HoldWorld

/-- **For the one world, trees come near every family of positive maps on the carriers that sums to one,** from
every situation where the carriers share a parity. By induction on the number of members. -/
theorem for_the_one_world_trees_come_near_every_family_of_positive_maps_on_the_carriers_that_sums_to_one
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) :
    ∀ (k : ℕ) (E : Fin k → M4), (∀ i, (E i).PosSemidef) → ∑ i, E i = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ S : ∀ s : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) k s,
        ∀ s : Fin 4 → Sit, par (s 1).2.2 = par (s 0).2.2 →
          ∀ (o : Fin k) (p q : W4), ‖(fullEff (S s) o - kr (E o) (1 : M4)) p q‖ ≤ ε := by
  intro k
  induction k with
  | zero =>
    intro E _ hsum ε _
    exfalso
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have h := congrFun (congrFun hsum ((0, 0) : Fin 2 × Fin 2)) (0, 0)
    rw [Matrix.zero_apply, Matrix.one_apply_eq] at h
    exact zero_ne_one h
  | succ n ih =>
    intro E hE hsum ε hε
    cases n with
    | zero =>
      refine ⟨fun s => LTreeM.leaf s 0, fun s _ o p q => ?_⟩
      have ho : o = 0 := Fin.ext (Nat.lt_one_iff.mp o.isLt)
      have hE0 : E 0 = 1 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
        exact hsum
      rw [ho, APFSib.StageThm.fullEff_leaf, if_pos rfl, hE0, APFSib.ResWorldThm.kron_one_oneG, sub_self,
        Matrix.zero_apply, norm_zero]
      exact hε.le
    | succ m =>
      have hB0 : 0 ≤ ∑ a, ∑ b, ‖E 0 a b‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      -- the share of the first member that is passed down
      have hδ0 : 0 < min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) := lt_min one_pos (by positivity)
      have hδ1 : min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) ≤ 1 := min_le_left _ _
      have hδB : min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) * (∑ a, ∑ b, ‖E 0 a b‖) ≤ ε / 3 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hB0).trans (share_le ε _ hε hB0)
      obtain ⟨Y, θ, F, hY, hFpos, hFsum, hT0, hTs⟩ :=
        APFSib.StepDownThm.a_family_of_positive_maps_that_sums_to_one_steps_down_by_one_member E hE hsum
          (min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖)))) hδ0 hδ1
      have hBF : 0 ≤ ∑ o, ∑ a, ∑ b, ‖F o a b‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hBFo : ∀ o, ∑ a, ∑ b, ‖F o a b‖ ≤ ∑ o, ∑ a, ∑ b, ‖F o a b‖ := fun o =>
        Finset.single_le_sum (f := fun o => ∑ a, ∑ b, ‖F o a b‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ o)
      obtain ⟨N, hN⟩ := ih F hFpos hFsum (ε / (3 * 65536)) (by positivity)
      obtain ⟨S, hS⟩ :=
        APFSib.StageThm.for_the_one_world_a_stage_of_two_answers_with_a_follow_on_after_the_second_wherever_the_carriers_share_a_parity
          sem h0 h1 h2 h3 N θ Y hY (ε / (3 * (1 + ∑ o, ∑ a, ∑ b, ‖F o a b‖))) (by positivity)
      refine ⟨S, fun s hs o p q => ?_⟩
      obtain ⟨hS0, hSs⟩ := hS s hs
      have hshare : ∀ p q : W4,
          ‖(kr (((min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) : ℝ) : ℂ) • E 0) (1 : M4)) p q‖ ≤ ε / 3 :=
        fun p q => (kr_smul_entry_le (E 0) _ hδ0.le p q).trans hδB
      rcases Fin.eq_zero_or_eq_succ o with ho | ⟨o', ho⟩
      · -- the first member
        rw [ho]
        have h1 := hS0 p q
        rw [hT0] at h1
        have e : (fullEff (S s) 0 - kr (E 0) (1 : M4)) p q =
            (fullEff (S s) 0 - kr (((1 - min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) : ℝ) : ℂ) • E 0) (1 : M4)) p q -
              (kr (((min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) : ℝ) : ℂ) • E 0) (1 : M4)) p q := by
          simp only [Matrix.sub_apply, kr_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast
          ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have h2 := hshare p q
        have h3 := part_le ε _ hε hBF
        linarith
      · -- a later member
        rw [ho]
        have h1 := hSs o' (F o') (ε / (3 * 65536)) (by positivity) (fun s' hs' p q => hN s' hs' o' p q) p q
        rw [hTs o'] at h1
        have e : (fullEff (S s) (Fin.succ o') - kr (E (Fin.succ o')) (1 : M4)) p q =
            (fullEff (S s) (Fin.succ o') - kr (E (Fin.succ o') +
              (if o' = 0 then ((min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) : ℝ) : ℂ) • E 0 else 0)) (1 : M4)) p q +
              (kr (if o' = 0 then ((min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) : ℝ) : ℂ) • E 0 else 0)
                (1 : M4)) p q := by
          simp only [Matrix.sub_apply, kr_apply, Matrix.add_apply]
          ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have h2 : ‖(kr (if o' = 0 then ((min 1 (ε / (3 * (1 + ∑ a, ∑ b, ‖E 0 a b‖))) : ℝ) : ℂ) • E 0 else 0)
            (1 : M4)) p q‖ ≤ ε / 3 := by
          by_cases h : o' = 0
          · rw [if_pos h]
            exact hshare p q
          · rw [if_neg h, kr_apply, Matrix.zero_apply, zero_mul, norm_zero]
            positivity
        have h3 : ε / (3 * (1 + ∑ o, ∑ a, ∑ b, ‖F o a b‖)) * (∑ a, ∑ b, ‖F o' a b‖) ≤ ε / 3 :=
          (mul_le_mul_of_nonneg_left (hBFo o') (by positivity)).trans (share_le ε _ hε hBF)
        have h4 : 65536 * (ε / (3 * 65536)) = ε / 3 := by
          ring
        linarith

/-- **For the one world, trees come near every measurement on rank four, on all four numbers.** It is the
hypothesis of the builder's row 262, in its second form. -/
theorem for_the_one_world_trees_come_near_every_measurement_on_rank_four_on_all_four_numbers
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2) :
    ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ T : LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) k s0,
        ∀ o (p q : W4),
        ‖(fullEff T o -
          APFTarget.kron (Matrix.of fun c c' => Es o (corners c) (corners c'))
            (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) p q‖ ≤ ε := by
  intro k Es hEs hsum ε hε
  obtain ⟨hpos, hone⟩ := a_family_on_rank_four_read_on_the_corners Es hEs hsum
  obtain ⟨S, hS⟩ :=
    for_the_one_world_trees_come_near_every_family_of_positive_maps_on_the_carriers_that_sums_to_one
      sem h0 h1 h2 h3 k (fun o => (Es o).submatrix corners corners) hpos hone ε hε
  exact ⟨S s0, fun o p q => hS s0 hs0.symm o p q⟩

/-- **For the one world, where the carriers share a parity, the joint meets the far end as ruled on rank four,**
with meetings read and with meetings held or read. It is the builder's row 262 with its hypothesis met. -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2) :
    APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) ∧
      APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0) (jointProcsH sem oneWorldMeets s0) :=
  APFOne.AssemblyEightThm.the_assembly_on_rank_four_given_trees_near_every_measurement_on_all_four_numbers
    sem h0 h1 h2 h3 s0 hs0
    (for_the_one_world_trees_come_near_every_measurement_on_rank_four_on_all_four_numbers sem h0 h1 h2 h3 s0 hs0)

/-- **Row 217 with both of its clauses met.** The one world's four instruments exist; a start whose carriers
share a parity exists; and for every sem with those instruments, at every s0 whose carriers share a parity, the
joint fragment meets the far end as ruled on rank four, with meetings read and with meetings held or read. -/
theorem the_one_worlds_instruments_exist_and_with_them_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four :
    (∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)) ∧
    (∃ s0 : Fin 4 → Sit, par (s0 0).2.2 = par (s0 1).2.2) ∧
    ∀ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) →
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) →
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) →
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) →
      ∀ s0 : Fin 4 → Sit, par (s0 0).2.2 = par (s0 1).2.2 →
        APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) ∧
          APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0)
            (jointProcsH sem oneWorldMeets s0) :=
  ⟨APFAssembly.from_the_mark_to_the_far_end_as_ruled_on_rank_four_for_the_one_worlds_joint.2.1,
    ⟨fun _ => (false, 0, ⟨0, 0, 0⟩), rfl⟩,
    fun sem h0 h1 h2 h3 s0 hs0 =>
      for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four
        sem h0 h1 h2 h3 s0 hs0⟩

end TheOneWorld

end APFSib.MeasureClauseThm
