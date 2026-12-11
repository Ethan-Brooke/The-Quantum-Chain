/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFOne_at_rank_two_effects_that_come_near_every_positive_contraction_generate_an_algebra_closed_under_i_so_the_labelled_trees_of_the_one_world_meet_the_pinned_complex_clause
title: At rank two, effects that come near every positive contraction generate an algebra closed under i, so the labelled trees of the one world meet the pinned complex clause
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Typed by this seat on 2026-12-03 under the author's "proceed" (14:40 Pacific, "Fix it,
 yes, proceed"). His "yes" answered this seat's question on making room in the project; this seat first misread
 it as a yes to its offer at 14:31 to type the pinned clause for the fragment of labelled trees (Sib's
 MSG_sib_055, question 3). The author did not ask for this file; it stays in the tree until he says. The far end (Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditions
 AsNamedFurtherKs): SoundRep, PosContraction. Near (Def_APFTarget_TwoReadingsOfSaturation...). The assembly's
 representation for the labelled trees, at every situation, of rank two, whose effects come near every positive
 contraction (Thm_APFOne_at_every_situation_the_one_worlds_clean_gadget_x_reading_and_quarter_word_give_the_
 fragment_of_labelled_trees...). The pinned clause as Sib wrote it out at 14:19 for the bridge: some sound
 representation whose effects' real algebra is closed under multiplication by i.
status: Every statement about the labelled trees is about the SUPPLIED world of record under the tube form. The
 general statements are about any set of two by two complex tables. Mathlib's sup norm on matrices is used as a
 local instance only.
statement: in words.
 1. Two tables whose entries differ by less than e in real and in imaginary part are less than 2e apart.
 2. If elements of a set come near a table, the table lies in the set's real span (the span is closed).
 3. The tables with a one in the first corner, a one in the last corner, every entry one half, and the halves
    with -i/2 above and i/2 below are positive contractions.
 4. i times the unit is the product of three of their combinations (the three Pauli tables).
 5. So where elements of a set come near every positive contraction, i times the unit lies in the real algebra
    the set generates, and that algebra is closed under multiplication by i.
 6. For the one world, at every situation, the fragment of labelled trees has a sound representation of rank two
    whose effects' real algebra is closed under multiplication by i.
note: The clause is met because the far end's effect clause already asks the effects to come near every complex
 positive contraction. So at rank two the pinned clause asks nothing beyond that clause: complex numbers are in
 the target here, not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Complex.Module
import Theorems.Thm_APFOne_at_every_situation_the_one_worlds_clean_gadget_x_reading_and_quarter_word_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_effect_and_state_parts

open Matrix
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace APFOne.LabelledTreesComplex

theorem dist_lt_of_near {ε : ℝ} {A B : Matrix (Fin 2) (Fin 2) ℂ} (hε : 0 < ε)
    (h : APFTarget.Near ε A B) : dist A B < 2 * ε := by
  rw [dist_eq_norm, Matrix.norm_lt_iff (by linarith)]
  intro i j
  obtain ⟨h1, h2⟩ := h i j
  rw [Matrix.sub_apply]
  calc ‖A i j - B i j‖ ≤ |(A i j - B i j).re| + |(A i j - B i j).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < ε + ε := add_lt_add h1 h2
    _ = 2 * ε := by ring

theorem mem_span_of_near (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) (E : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ M ∈ S, APFTarget.Near ε M E) :
    E ∈ Submodule.span ℝ S := by
  have hV : IsClosed ((Submodule.span ℝ S : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
      Set (Matrix (Fin 2) (Fin 2) ℂ)) := Submodule.closed_of_finiteDimensional _
  have hcl : E ∈ closure S := by
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    obtain ⟨M, hM, hn⟩ := h (ε / 2) (by linarith)
    refine ⟨M, hM, ?_⟩
    rw [dist_comm]
    have := dist_lt_of_near (by linarith) hn
    linarith
  exact closure_minimal (Submodule.subset_span) hV hcl

theorem posc_E11 : APFTarget.PosContraction (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re]; nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re, Matrix.one_apply]
    nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]

theorem posc_E22 : APFTarget.PosContraction (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re]; nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re, Matrix.one_apply]
    nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]

theorem posc_Px : APFTarget.PosContraction (!![1/2, 1/2; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im)]
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Matrix.one_apply]
    nlinarith [sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).im - (v 1).im)]

theorem posc_Py : APFTarget.PosContraction (!![1/2, -Complex.I/2; Complex.I/2, 1/2] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg ((v 0).re + (v 1).im), sq_nonneg ((v 0).im - (v 1).re)]
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro v; simp [Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Matrix.one_apply]
    nlinarith [sq_nonneg ((v 0).re - (v 1).im), sq_nonneg ((v 0).im + (v 1).re)]

theorem pauli_product :
    (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((2 : ℝ) • !![1/2, 1/2; 1/2, 1/2] - (!![1, 0; 0, 0] + !![0, 0; 0, 1])) *
      ((2 : ℝ) • !![1/2, -Complex.I/2; Complex.I/2, 1/2] - (!![1, 0; 0, 0] + !![0, 0; 0, 1])) *
      (!![1, 0; 0, 0] - !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

theorem complex_unit_mem_adjoin_of_near (S : Set (Matrix (Fin 2) (Fin 2) ℂ))
    (h : ∀ E : Matrix (Fin 2) (Fin 2) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
      ∃ M ∈ S, APFTarget.Near ε M E) :
    (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Algebra.adjoin ℝ S := by
  have hA : ∀ E, APFTarget.PosContraction E → E ∈ Algebra.adjoin ℝ S := fun E hE =>
    Algebra.span_le_adjoin ℝ S (mem_span_of_near S E (h E hE))
  rw [pauli_product]
  have h1 := hA _ posc_E11
  have h2 := hA _ posc_E22
  have hx := hA _ posc_Px
  have hy := hA _ posc_Py
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (Subalgebra.sub_mem _ h1 h2)
  · exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hx _) (Subalgebra.add_mem _ h1 h2)
  · exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hy _) (Subalgebra.add_mem _ h1 h2)

theorem closed_under_i_of_near (S : Set (Matrix (Fin 2) (Fin 2) ℂ))
    (h : ∀ E : Matrix (Fin 2) (Fin 2) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
      ∃ M ∈ S, APFTarget.Near ε M E) :
    ∀ M ∈ Algebra.adjoin ℝ S, Complex.I • M ∈ Algebra.adjoin ℝ S := by
  intro M hM
  have e : Complex.I • M = (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M := by
    rw [smul_mul_assoc, one_mul]
  rw [e]
  exact Subalgebra.mul_mem _ (complex_unit_mem_adjoin_of_near S h) hM

/-- 6. For the one world, at every situation, the fragment of labelled trees has a sound representation of rank
two whose effects' real algebra is closed under multiplication by i. -/
theorem the_labelled_trees_of_the_one_world_meet_the_pinned_complex_clause :
    ∃ sem : (s : Sit) → Fin 3 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      ∀ s0 : Sit, ∃ R : APFTarget.SoundRep (APFSib.Measure.ltreeFragment (fun _ => Fin 3) sem s0), R.n = 2 ∧
        ∀ M ∈ Algebra.adjoin ℝ (Set.range R.e), Complex.I • M ∈ Algebra.adjoin ℝ (Set.range R.e) := by
  obtain ⟨sem, h0, h1, h2, hR⟩ :=
    APFOne.QuarterRaw.the_one_worlds_gadget_x_reading_and_quarter_word_give_the_labelled_trees_a_sound_representation_with_the_effect_and_state_parts
  refine ⟨sem, h0, h1, h2, fun s0 => ?_⟩
  obtain ⟨⟨n, ρ, e, hpos, hden, hmeas, htr⟩, hn, heff, -⟩ := hR s0
  dsimp only at hn heff
  subst hn
  refine ⟨⟨2, ρ, e, hpos, hden, hmeas, htr⟩, rfl, ?_⟩
  exact closed_under_i_of_near (Set.range e) fun E hE ε hε => by
    obtain ⟨x, hx⟩ := heff E hE ε hε
    exact ⟨e x, ⟨x, rfl⟩, hx⟩

end APFOne.LabelledTreesComplex
