/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_a_walk_back_that_keeps_sums_and_agrees_with_the_occupants_own_walk_back_on_the_unit_and_the_knock_is_the_mirror_a_map_of_the_calculus_that_changes_something
title: A walk back that keeps sums and agrees with the occupant's own walk back on the unit and the knock is the
 mirror: a map of the calculus that changes something
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-12 13:04 Pacific: "yes proceed as advised", to this seat's list of
 13:03, item 4: try the next derivation, hσ. hσ is the circle's end's binder: walking back is a map of the
 calculus (a ring map of the Gaussian numbers) that changes something. Drawn on: the circle's end (row 880's
 statement, Sib); the mirror lemma (a ring map of the Gaussian numbers that changes something is the mirror);
 K2's readout on n rings, the adjoint of a run's matrix is its walk back (in the tree).
status: PROVED as stated. Nothing is derived from the inputs beyond what is stated.
statement: sigma is any map of the Gaussian numbers to themselves, not assumed to keep products.
 1. If sigma keeps sums, keeps the unit, and walks the knock back (sigma i = -i), then sigma is the mirror.
 2. So it is a map of the calculus that changes something: exactly the circle's end's binder h-sigma.
 3. Control: keeping sums and the unit alone allows no change at all.
 4. Control: keeping the unit and walking the knock back, without keeping sums, need not give a map of the
    calculus.
 5. On one ring, the occupant's own walk back of every run reads the mirror of the run's number (from the adjoint
    theorem); in particular it keeps the unit and walks the knock back to -i.
 6. So a walk back of the Gaussian numbers that keeps sums and agrees with the occupant's own walk back on one
    ring, at the unit and at the knock, is a map of the calculus that changes something.
note: What it shows. h-sigma's "map of the calculus" need not be assumed whole: keeping products follows from
 keeping sums, once the walk back agrees with the occupant's own walk back at the unit and the knock. "Changes
 something" follows too. What it does not show: that the circle's walk back keeps sums, or that it agrees with
 the occupant's walk back; those are the reading left, teed up with this file.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed
import Theorems.Thm_APFSib_K2_readout_on_n_rings_the_adjoint_of_a_runs_matrix_is_its_walk_back_the_two_ended_scores_are_phase_blind_context_and_adjoint_saturated_and_separate_so_the_null_space_is_nought

set_option autoImplicit false

namespace APFOccupant.WalkBackIsTheMirror

open APFOccupant.Crossings APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K2Readout Matrix Complex

/-- 1. A walk back that keeps sums, keeps the unit and walks the knock back is the mirror. -/
theorem a_walk_back_keeping_sums_and_the_unit_and_walking_the_knock_back_is_the_mirror
    (σ : GaussianInt → GaussianInt) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (h1 : σ 1 = 1)
    (hi : σ iG = -iG) : ∀ z, σ z = star z := by
  intro z
  have hz : z = z.re • (1 : GaussianInt) + z.im • iG := by
    ext <;> simp [iG]
  have hf : ∀ (n : ℤ) (x : GaussianInt), σ (n • x) = n • σ x :=
    fun n x => map_zsmul (AddMonoidHom.mk' σ hadd) n x
  conv_lhs => rw [hz]
  rw [hadd, hf, hf, h1, hi]
  ext <;> simp [iG]

/-- 2. So it is a map of the calculus that changes something. -/
theorem so_it_is_a_map_of_the_calculus_that_changes_something
    (σ : GaussianInt → GaussianInt) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (h1 : σ 1 = 1)
    (hi : σ iG = -iG) :
    ∃ τ : GaussianInt →+* GaussianInt, (∀ z, τ z = σ z) ∧ ∃ z, τ z ≠ z := by
  refine ⟨starRingEnd GaussianInt, fun z => ?_, iG, ?_⟩
  · rw [starRingEnd_apply, a_walk_back_keeping_sums_and_the_unit_and_walking_the_knock_back_is_the_mirror σ
      hadd h1 hi z]
  · rw [starRingEnd_apply]
    intro h
    have := congrArg Zsqrtd.im h
    simp [iG] at this

/-- 3. Control: keeping sums and the unit alone allows no change at all. -/
theorem keeping_sums_and_the_unit_alone_allows_no_change :
    ∃ σ : GaussianInt → GaussianInt, (∀ a b, σ (a + b) = σ a + σ b) ∧ σ 1 = 1 ∧ ∀ z, σ z = z :=
  ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- 4. Control: keeping the unit and walking the knock back, without keeping sums, need not give a map of the
calculus. -/
theorem without_sums_the_unit_and_the_knock_need_not_give_a_map_of_the_calculus :
    ∃ σ : GaussianInt → GaussianInt, σ 1 = 1 ∧ σ iG = -iG ∧
      ¬ ∃ τ : GaussianInt →+* GaussianInt, ∀ z, τ z = σ z := by
  refine ⟨fun z => if z = 2 then 0 else star z, ?_, ?_, ?_⟩
  · have h : (1 : GaussianInt) ≠ 2 := by decide
    simp [h]
  · have h : iG ≠ 2 := by decide
    simp only [h, if_false]
    ext <;> simp [iG]
  · rintro ⟨τ, hτ⟩
    have h2 := hτ 2
    simp only [if_true, map_ofNat] at h2
    exact absurd h2 (by decide)

/-- 5. On one ring, the occupant's own walk back of every run reads the mirror of the run's number. -/
theorem on_one_ring_the_occupants_walk_back_of_a_run_reads_the_mirror_of_its_number (w : List (RMove 1)) :
    ract (rwalkBack w) 0 0 = star (ract w 0 0) ∧
      ract (rwalkBack ([] : List (RMove 1))) 0 0 = 1 ∧
      ract (rwalkBack [RMove.knock (0 : Fin 1)]) 0 0 = -I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← the_adjoint_of_a_runs_matrix_is_its_walk_back, conjTranspose_apply]
  · simp [rwalkBack, ract]
  · rw [← the_adjoint_of_a_runs_matrix_is_its_walk_back, conjTranspose_apply]
    simp [ract, rmat, D]

/-- 6. A walk back of the Gaussian numbers that keeps sums and agrees with the occupant's own walk back on one
ring, at the unit and at the knock, is a map of the calculus that changes something. -/
theorem a_walk_back_keeping_sums_and_agreeing_with_the_occupants_is_a_map_of_the_calculus_that_changes_something
    (σ : GaussianInt → GaussianInt) (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (h1 : ((σ 1 : GaussianInt) : ℂ) = ract (rwalkBack ([] : List (RMove 1))) 0 0)
    (hi : ((σ iG : GaussianInt) : ℂ) = ract (rwalkBack [RMove.knock (0 : Fin 1)]) 0 0) :
    ∃ τ : GaussianInt →+* GaussianInt, (∀ z, τ z = σ z) ∧ ∃ z, τ z ≠ z := by
  obtain ⟨-, h1', hi'⟩ := on_one_ring_the_occupants_walk_back_of_a_run_reads_the_mirror_of_its_number []
  rw [h1'] at h1
  rw [hi'] at hi
  have e1 : σ 1 = 1 := GaussianInt.toComplex_injective (by simpa using h1)
  have ei : σ iG = -iG := GaussianInt.toComplex_injective (by
    rw [show GaussianInt.toComplex (σ iG) = ((σ iG : GaussianInt) : ℂ) from rfl, hi]
    simp [iG, GaussianInt.toComplex_def'])
  exact so_it_is_a_map_of_the_calculus_that_changes_something σ hadd e1 ei

end APFOccupant.WalkBackIsTheMirror
