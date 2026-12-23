/-
name: APFAuditor_the_completed_score_on_any_kept_records_at_one_positive_cost_meets_K1_as_Paper_5_asks_it_with_nothing_asked_of_holds_or_of_which_readings_are_met
title: The completed score on any kept records at one positive cost meets K1 as Paper 5 asks it, with nothing asked of holds or of which readings are met
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 278, Closet auditor/278-db1621ef, 22 December 2026, on MSG builder 612; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A score that adds, over finitely many records at one positive cost, the product of what the record sees of the test and of the preparation
    meets K1 as Paper 5 asks it (row 4048).
 2. K1's table read on two numbers through their outputs is such a sum over the records that the outputs are party to.
 3. So the completed score of row 4051, on any kept records, any listed outputs and any sides named for them, meets it. No rule of holds
    is used, and it is not asked that every reading be met.
note: The Auditor: faithfulness after reduction does not by itself certify that the coordinates faithfully encode the original experiment. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_WhatACompletedClassReadsOnTheListedOutputsAndTheCompletedScoreOnASetOfKeptRecords
import Theorems.Thm_APFBuilder_K1_as_Paper_5_asks_it_holds_on_every_occupant_of_B06_whose_context_is_held_rings_on_the_physical_objects_of_that_context_and_the_records_it_keeps

set_option autoImplicit false

namespace APFAuditor.Paid278

open APFPaper5.K1 APFBuilder.K1Closed APFSib.K1OnRecords APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

variable {Q W ι : Type*}

theorem spansImage {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Q → V) :
    let Un := Submodule.span ℝ (Set.range f)
    Submodule.span ℝ (Set.range (fun x => (⟨f x, Submodule.subset_span (Set.mem_range_self x)⟩ : Un))) = ⊤ := by
  intro Un
  let g : Q → Un := fun x => ⟨f x, Submodule.subset_span (Set.mem_range_self x)⟩
  let L := Submodule.span ℝ (Set.range g)
  have a : Un ≤ L.map Un.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨g x, Submodule.subset_span (Set.mem_range_self (f := g) x), rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, ey⟩ := a x.property
  have e : y = x := Subtype.ext ey
  exact e ▸ hy

theorem paid [Fintype W] (f : Q → W → ℝ) {eps : ℝ} (pos : 0 < eps) :
    K1Holds (fun e p => ∑ a, eps * (f e a * f p a)) := by
  let Un := Submodule.span ℝ (Set.range f)
  let g : Q → Un := fun x => ⟨f x, Submodule.subset_span (Set.mem_range_self x)⟩
  let F : Un → Un → ℝ := fun x y => ∑ a, eps * (x.val a * y.val a)
  have bil : IsBilinear F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y z
      simp [F, add_mul, mul_add, Finset.sum_add_distrib]
    · intro r x y
      simp only [F, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    · intro x y z
      simp [F, mul_add, Finset.sum_add_distrib]
    · intro r x y
      simp only [F, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  have diag : ∀ x, 0 ≤ F x x ∧ (F x x = 0 → x = 0) := by
    intro x
    have h : ∀ a ∈ Finset.univ, 0 ≤ eps * (x.val a * x.val a) :=
      fun a _ => mul_nonneg pos.le (mul_self_nonneg _)
    refine ⟨Finset.sum_nonneg h, fun e => Subtype.ext (funext fun a => ?_)⟩
    have t := (Finset.sum_eq_zero_iff_of_nonneg h).mp e a (Finset.mem_univ a)
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp t).resolve_left pos.ne')
  have sym : ∀ x y, F x y = F y x :=
    fun x y => Finset.sum_congr rfl (fun a _ => by rw [mul_comm (x.val a)])
  have non : IsNondegenerate F :=
    ⟨fun x h => (diag x).2 (h x), fun y h => (diag y).2 (h y)⟩
  exact a_score_read_by_classes_that_span_meets_K1 g (spansImage f) F bil non sym diag

theorem cross [Fintype W] [Fintype ι] (w : W → ℝ) (a : ι → W → Bool) (x y : ι → ℝ) :
    tableForm (atomTable w a) x y =
      ∑ r, w r * ((∑ i, x i * ind (a i r)) * (∑ j, y j * ind (a j r))) := by
  unfold tableForm atomTable
  have h : ∀ i j, x i * (∑ r, w r * (ind (a i r) * ind (a j r))) * y j =
      ∑ r, w r * ((x i * ind (a i r)) * (y j * ind (a j r))) := by
    intro i j
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [h]
  calc
    _ = ∑ i, ∑ r, ∑ j, w r * ((x i * ind (a i r)) * (y j * ind (a j r))) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ r, ∑ i, ∑ j, w r * ((x i * ind (a i r)) * (y j * ind (a j r))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])

theorem parties [Fintype W] [Fintype ι] (a : ι → W → Bool) (x : Q → ι → ℝ) {eps : ℝ}
    (pos : 0 < eps) : K1Holds (fun e p => tableForm (atomTable (fun _ => eps) a) (x e) (x p)) := by
  simp_rw [cross]
  exact paid (fun e r => ∑ i, x e i * ind (a i r)) pos

theorem exact612 {n : ℕ} {T Pr : Type*} [DecidableEq T] (side : T → Q → Bool)
    (out : Fin n × Bool → T) (s : Fin n × Bool → Bool) (M : Pr → Set W) (A : Pr → Set W → T → Prop)
    (V : Pr → T → Set W → Prop) (K : Finset W) {eps : ℝ} (pos : 0 < eps) :
    K1Holds (completedScore side out s M A V K eps) :=
  parties (partyMark (outKeeps M A V out K)) (fun q => outCoord (phases (readOf side out s q))) pos

end APFAuditor.Paid278
