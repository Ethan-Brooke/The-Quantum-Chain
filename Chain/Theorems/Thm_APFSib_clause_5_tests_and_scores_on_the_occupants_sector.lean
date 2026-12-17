/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_clause_5_tests_and_scores_on_the_occupants_sector
title: Clause 5's tests and scores on the occupant's sector: every completed experiment reads as a reading of its
 middle run, so for any numbers prepared and any effects read the agreement of completed experiments is kept before
 and after every run; with every number and effect it is row 918's relation, with every two-ended score it is equality
 of maps; ring-count readouts are closed under the runs and give a coarser relation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 18:33 Pacific: "lets follow up on clause 5". Auditor 193A on Sib 536 (row 2226):
 statement 2 passes; keep row 918 and defer the end swap, because Paper 5 Supplement Definition 14.1 asks agreement of
 definedness for every admissible preparation and terminal test and agreement of every scalar ledger score, and the
 instantiation still needs a demonstration that those tests and scores are exhausted or reflected on the proposed
 sector.
status: PROVED (standard axioms).
statement: in words. A completed experiment on the sector: a preparation run p, the run w, a test run s, then a
 readout. 1. A map read after another moves the effect back (Q y reading E is y reading Qᴴ E Q); the two-ended score
 likewise. 2. Every completed experiment is a reading of its middle run at p's number and at the effect s moves back;
 every completed two-ended score is one of the middle run. 3. Clause 5 for any preparations and readouts: for any
 numbers X0 and effects E0 (or any two-ended scores), agreement on every completed experiment is kept before and after
 every run; every run is defined at every number, so the domains agree. 4. Reflected: with every number and effect the
 completed experiments give row 918's relation; with every two-ended score they give equal maps. 5. The size and the
 ratio reading are kept when the unit is read. 6. Ring-count (diagonal) effects are closed under the runs. 7. Control:
 with two rings or more a knock of the first ring reads as nothing under every ring-count effect, but not at every
 number and effect: the readout family decides the relation, not whether it is a congruence.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies

set_option autoImplicit false

namespace APFSib.ClauseFiveOnTheSector

open APFOccupant.RingWordsSpread APFSib.K2OnTallies Matrix

variable {n : ℕ}

/-- 1. A map read after another moves the effect back: the state at `Q y` reading `E` is the state at `y`
reading `Qᴴ E Q`. -/
theorem a_map_read_after_moves_the_effect_back (Q E : Matrix (Fin n) (Fin n) GaussianInt) (y : Fin n → GaussianInt) :
    readZ (Q *ᵥ y) E = readZ y (Qᴴ * E * Q) := by
  unfold readZ scoreZ
  rw [star_mulVec, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- 1. The two-ended score likewise: `x` in through `P`, `y` out through `Q`. -/
theorem a_two_ended_score_moves_back (P Q X : Matrix (Fin n) (Fin n) GaussianInt) (x y : Fin n → GaussianInt) :
    scoreZ x y (Q * X * P) = scoreZ (P *ᵥ x) (Qᴴ *ᵥ y) X := by
  unfold scoreZ
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- 2. **Every completed experiment on the sector is a reading of its middle run.** A preparation run `p`, the run
`w`, a test run `s`, then a readout `E` at the number `x`: the readout is `w`'s reading at `p`'s number and at the
effect `s` moves back. -/
theorem every_completed_experiment_is_a_reading_of_its_middle_run (s w p : List (RMove n))
    (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt) :
    readZ (ractZ (s ++ w ++ p) *ᵥ x) E = readZ (ractZ w *ᵥ (ractZ p *ᵥ x)) ((ractZ s)ᴴ * E * ractZ s) := by
  rw [ractZ_append, ractZ_append, ← mulVec_mulVec, ← mulVec_mulVec, a_map_read_after_moves_the_effect_back]

/-- 2. The same for the two-ended score. -/
theorem every_completed_two_ended_score_is_one_of_its_middle_run (s w p : List (RMove n))
    (x y : Fin n → GaussianInt) :
    scoreZ x y (ractZ (s ++ w ++ p)) = scoreZ (ractZ p *ᵥ x) ((ractZ s)ᴴ *ᵥ y) (ractZ w) := by
  rw [ractZ_append, ractZ_append, a_two_ended_score_moves_back]

/-- 3. **Clause 5 for any preparations and readouts.** Take any numbers `X0` to prepare and any effects `E0` to
read, and call two runs equivalent when every completed experiment (a preparation run, the run, a test run, then a
readout of `E0` at a number of `X0`) reads the same. Every run is defined at every number, so the domains agree.
The equivalence is kept before and after every run. -/
theorem clause_5_for_any_preparations_and_readouts (X0 : Set (Fin n → GaussianInt))
    (E0 : Set (Matrix (Fin n) (Fin n) GaussianInt)) (w w' : List (RMove n))
    (h : ∀ s p, ∀ x ∈ X0, ∀ E ∈ E0, readZ (ractZ (s ++ w ++ p) *ᵥ x) E = readZ (ractZ (s ++ w' ++ p) *ᵥ x) E)
    (a b : List (RMove n)) :
    ∀ s p, ∀ x ∈ X0, ∀ E ∈ E0, readZ (ractZ (s ++ (a ++ w ++ b) ++ p) *ᵥ x) E =
      readZ (ractZ (s ++ (a ++ w' ++ b) ++ p) *ᵥ x) E := by
  intro s p x hx E hE
  have e1 : s ++ (a ++ w ++ b) ++ p = (s ++ a) ++ w ++ (b ++ p) := by simp
  have e2 : s ++ (a ++ w' ++ b) ++ p = (s ++ a) ++ w' ++ (b ++ p) := by simp
  rw [e1, e2]
  exact h (s ++ a) (b ++ p) x hx E hE

/-- 3. The same for the two-ended scores, if they are among the completed scores. -/
theorem clause_5_for_any_two_ended_scores (X0 Y0 : Set (Fin n → GaussianInt)) (w w' : List (RMove n))
    (h : ∀ s p, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y (ractZ (s ++ w ++ p)) = scoreZ x y (ractZ (s ++ w' ++ p)))
    (a b : List (RMove n)) :
    ∀ s p, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y (ractZ (s ++ (a ++ w ++ b) ++ p)) =
      scoreZ x y (ractZ (s ++ (a ++ w' ++ b) ++ p)) := by
  intro s p x hx y hy
  have e1 : s ++ (a ++ w ++ b) ++ p = (s ++ a) ++ w ++ (b ++ p) := by simp
  have e2 : s ++ (a ++ w' ++ b) ++ p = (s ++ a) ++ w' ++ (b ++ p) := by simp
  rw [e1, e2]
  exact h (s ++ a) (b ++ p) x hx y hy

/-- 4. **Reflected.** With every number and every effect to read, the completed experiments read the same exactly
when the two runs read the same at every number and effect: row 918's relation. -/
theorem with_every_number_and_effect_the_completed_experiments_give_row_918s_relation (w w' : List (RMove n)) :
    (∀ s p (x : Fin n → GaussianInt) E, readZ (ractZ (s ++ w ++ p) *ᵥ x) E = readZ (ractZ (s ++ w' ++ p) *ᵥ x) E) ↔
      ∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E := by
  constructor
  · intro h x E
    simpa using h [] [] x E
  · intro h s p x E
    rw [every_completed_experiment_is_a_reading_of_its_middle_run,
      every_completed_experiment_is_a_reading_of_its_middle_run]
    exact h _ _

/-- 4. With every number in and out, the completed two-ended scores agree exactly when the two maps are equal. -/
theorem with_every_two_ended_score_the_runs_are_equal_maps (w w' : List (RMove n)) :
    (∀ s p (x y : Fin n → GaussianInt), scoreZ x y (ractZ (s ++ w ++ p)) = scoreZ x y (ractZ (s ++ w' ++ p))) ↔
      ractZ w = ractZ w' := by
  constructor
  · intro h
    have h0 : ∀ x y : Fin n → GaussianInt, scoreZ x y (ractZ w - ractZ w') = 0 := fun x y => by
      rw [scoreZ_sub_map]; simpa using sub_eq_zero.mpr (h [] [] x y)
    exact sub_eq_zero.mp ((the_score_null_space_on_tallies_is_nought _).mp h0)
  · intro h s p x y
    rw [ractZ_append, ractZ_append, ractZ_append, ractZ_append, h]

/-- 5. The scores of record are kept: if the unit is among the effects read, equivalent runs leave numbers of one
size, and their ratio readings agree. -/
theorem the_size_and_the_ratio_reading_are_kept (X0 : Set (Fin n → GaussianInt))
    (E0 : Set (Matrix (Fin n) (Fin n) GaussianInt)) (h1 : (1 : Matrix (Fin n) (Fin n) GaussianInt) ∈ E0)
    (w w' : List (RMove n)) (h : ∀ x ∈ X0, ∀ E ∈ E0, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) :
    ∀ x ∈ X0, sizeZ (ractZ w *ᵥ x) = sizeZ (ractZ w' *ᵥ x) ∧
      ∀ E ∈ E0, readQ (ractZ w *ᵥ x) E = readQ (ractZ w' *ᵥ x) E := by
  intro x hx
  have hs : sizeZ (ractZ w *ᵥ x) = sizeZ (ractZ w' *ᵥ x) := h x hx 1 h1
  refine ⟨hs, fun E hE => ?_⟩
  rw [readQ, readQ, h x hx E hE, hs]

/-- 6. A move turns a ring-count effect (a diagonal one) into a ring-count effect. -/
theorem a_move_keeps_ring_counts (m : RMove n) (d : Fin n → GaussianInt) :
    ∃ d' : Fin n → GaussianInt, (rmatZ m)ᴴ * diagonal d * rmatZ m = diagonal d' := by
  cases m with
  | knock k =>
    refine ⟨fun j => star (Function.update (1 : Fin n → GaussianInt) k ⟨0, 1⟩ j) * d j *
      Function.update (1 : Fin n → GaussianInt) k ⟨0, 1⟩ j, ?_⟩
    simp only [rmatZ, diagonal_conjTranspose, diagonal_mul_diagonal]
    rfl
  | exch σ =>
    refine ⟨fun a => d (σ.symm a), Matrix.ext fun a b => ?_⟩
    simp only [rmatZ, mul_apply, conjTranspose_apply, of_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, Finset.sum_eq_single (σ.symm a)]
      · simp
      · intro k _ hk
        have : a ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · simp
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : a = σ k
      · have h2 : b ≠ σ k := fun h => hab (h1.trans h.symm)
        simp [h2]
      · simp [h1]

/-- 6. **The ring-count effects are closed under the sector's runs**: a run moves a diagonal effect back to a
diagonal effect. -/
theorem a_run_keeps_ring_counts (w : List (RMove n)) (d : Fin n → GaussianInt) :
    ∃ d' : Fin n → GaussianInt, (ractZ w)ᴴ * diagonal d * ractZ w = diagonal d' := by
  induction w generalizing d with
  | nil => exact ⟨d, by simp [ractZ]⟩
  | cons m w ih =>
    obtain ⟨d1, h1⟩ := a_move_keeps_ring_counts m d
    obtain ⟨d2, h2⟩ := ih d1
    refine ⟨d2, ?_⟩
    rw [ractZ, conjTranspose_mul, ← h2, ← h1]
    simp only [Matrix.mul_assoc]

/-- 7. A knock of one ring reads as doing nothing under every ring-count effect, at every number. -/
theorem a_knock_reads_as_nothing_under_ring_counts (k : Fin n) (x : Fin n → GaussianInt) (d : Fin n → GaussianInt) :
    readZ (ractZ [RMove.knock k] *ᵥ x) (diagonal d) = readZ (ractZ [] *ᵥ x) (diagonal d) := by
  rw [a_map_read_after_moves_the_effect_back, a_map_read_after_moves_the_effect_back]
  congr 1
  simp only [ractZ, rmatZ, Matrix.mul_one, conjTranspose_one, Matrix.one_mul, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = k
  · subst h
    simp only [Function.update_self, Pi.star_apply]
    rw [mul_comm, ← mul_assoc]
    have : (⟨0, 1⟩ : GaussianInt) * star (⟨0, 1⟩ : GaussianInt) = 1 := by ext <;> simp
    rw [this, one_mul]
  · simp [Function.update_of_ne h]

/-- 7. **Control: the readout family decides the relation.** With two rings or more, a knock of the first ring and
the empty run read alike under every ring-count effect at every number, but not at every number and effect. -/
theorem the_readouts_decide_the_relation (hn : 2 ≤ n) :
    (∀ x d, readZ (ractZ [RMove.knock (⟨0, by omega⟩ : Fin n)] *ᵥ x) (diagonal d) =
        readZ (ractZ ([] : List (RMove n)) *ᵥ x) (diagonal d)) ∧
      ¬ ∀ x E, readZ (ractZ [RMove.knock (⟨0, by omega⟩ : Fin n)] *ᵥ x) E =
        readZ (ractZ ([] : List (RMove n)) *ᵥ x) E := by
  refine ⟨fun x d => a_knock_reads_as_nothing_under_ring_counts _ x d, fun h => ?_⟩
  obtain ⟨c, _, hc⟩ := (two_runs_told_apart_on_tallies (by omega) _ _).1 h
  have h0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [ractZ, rmatZ] at h0 h1
  rw [← h1] at h0
  have := congrArg Zsqrtd.re h0
  simp at this

end APFSib.ClauseFiveOnTheSector
