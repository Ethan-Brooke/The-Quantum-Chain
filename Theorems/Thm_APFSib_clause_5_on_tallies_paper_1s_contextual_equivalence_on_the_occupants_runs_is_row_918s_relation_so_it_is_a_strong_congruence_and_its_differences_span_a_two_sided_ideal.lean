/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_clause_5_on_tallies_paper_1s_contextual_equivalence_on_the_occupants_runs_is_row_918s_relation_so_it_is_a_strong_congruence_and_its_differences_span_a_two_sided_ideal
title: Clause 5 on tallies: Paper 1's contextual equivalence on the occupant's runs is row 918's relation, so it is a
 strong congruence, and its differences span a two-sided ideal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 14:46 Pacific: "Do them all in order" (third of four). The B27 walk (14
 December) found no theorem of congruence in the ends' closure; the Prove2Me Paper 1 congruence (Thm_APFPaper1_
 ContextualEquivalence_congruence) is for any data. Built on it and on row 918 (the K2 end on tallies).
status: PROVED (standard axioms).
statement: in words. The occupant's moves on n rings (n at least one), read on Gaussian-integer numbers.
 1. A composite's list is the second word's list, then the first's.
 2. (The join.) Paper 1's contextual equivalence of two words, with every word defined and every word an ambient
    word, holds exactly when the two words give the same reading at every number and every effect: row 918's
    clause 7 relation. By row 918 that is equality of their maps up to a Gaussian unit.
 3. (Paper 1's congruence, on these words.) That relation is kept under every word before and every word after.
 4. (Clause 5 on tallies.) Two runs that give the same reading at every number and every effect still do with any
    run before them and any run after them.
 5. (The null ideal on runs.) The whole-number span of the differences of the maps of runs that give the same
    readings is kept by every run's map on the left and on the right.
note: What it shows. Clause 5, strong contextual congruence, is the Supplement's Theorem 14.2: Paper 1's
 equivalence restricted to the completed readout boundary is a strong congruence, and the differences of
 equivalent words span a two-sided ideal. Here Paper 1's relation is joined to row 918's runs and readings, so
 Paper 1's theorem applies to the occupant's words, and the ideal holds for the runs' maps; since twice every map
 is a whole combination of runs (row 918), it holds for the algebra up to the factor four. Domain agreement is
 trivial here, every run being defined everywhere. This file is not in the ends' closure: it imports row 918, and
 row 918 does not import it. Research row: not an installed count change (record 196). No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOccupantsRunsOnTalliesAsPaper1WordsAtOneBoundaryAWordsListOfMovesAndWhatEveryEffectReadsAfterIt
import Theorems.Thm_APFPaper1_ContextualEquivalence_congruence
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies

set_option autoImplicit false

namespace APFSib.CongruenceOnTallies

open APFPaper1.Continuation APFOccupant.RingWordsSpread APFSib.K2OnTallies Matrix

variable {n : ℕ}

/-- 1. A composite's list is the second word's list, then the first's. -/
theorem the_list_of_a_composite {g h k : Unit} (P : Word (TFrag n) g h) (W : Word (TFrag n) h k) :
    wordList (P.append W) = wordList W ++ wordList P := by
  induction P with
  | nil _ => simp [Word.append, wordList]
  | cons f w ih => simp [Word.append, wordList, ih, List.append_assoc]

/-- 2. **The join.** Paper 1's contextual equivalence on the occupant's runs is row 918's relation. -/
theorem paper_1s_equivalence_on_the_occupants_runs_is_the_same_reading_at_every_number_and_effect (hn : 0 < n)
    (W W' : Word (TFrag n) () ()) :
    ContextEq (tallyDefd n) (tallyValue n) (fun _ _ _ => True) W W' ↔
      ∀ x E, readZ (ractZ (wordList W) *ᵥ x) E = readZ (ractZ (wordList W') *ᵥ x) E := by
  constructor
  · intro h x E
    have h1 := congrFun ((h () () (Word.nil ()) (Word.nil ()) x trivial trivial).2 trivial trivial) E
    simpa [tallyValue, sandwich, the_list_of_a_composite, wordList] using h1
  · intro h
    obtain ⟨c, hc, hw⟩ := (two_runs_told_apart_on_tallies hn _ _).1 h
    intro g d P S x _ _
    refine ⟨Iff.rfl, fun _ _ => ?_⟩
    funext E
    simp only [tallyValue, sandwich, the_list_of_a_composite]
    have key : ractZ ((wordList S ++ wordList W) ++ wordList P) =
        c • ractZ ((wordList S ++ wordList W') ++ wordList P) := by
      rw [ractZ_append, ractZ_append, ractZ_append, ractZ_append, hw, Matrix.mul_smul, Matrix.smul_mul]
    exact (two_runs_told_apart_on_tallies hn _ _).2 ⟨c, hc, key⟩ x E

/-- 3. Paper 1's congruence, on the occupant's runs. -/
theorem on_the_occupants_runs_the_equivalence_is_kept_before_and_after {a' a b b' : Unit}
    (Lw : Word (TFrag n) a' a) (Rw : Word (TFrag n) b b') (W W' : Word (TFrag n) a b)
    (hW : ContextEq (tallyDefd n) (tallyValue n) (fun _ _ _ => True) W W') :
    ContextEq (tallyDefd n) (tallyValue n) (fun _ _ _ => True) (Lw.append (W.append Rw)) (Lw.append (W'.append Rw)) :=
  contextEq_sandwich_all _ _ Lw Rw W W' hW

/-- 4. **Clause 5 on tallies.** -/
theorem clause_5_on_tallies (hn : 0 < n) (Lw Rw W W' : Word (TFrag n) () ())
    (h : ∀ x E, readZ (ractZ (wordList W) *ᵥ x) E = readZ (ractZ (wordList W') *ᵥ x) E) :
    ∀ x E, readZ (ractZ (wordList (Lw.append (W.append Rw))) *ᵥ x) E =
      readZ (ractZ (wordList (Lw.append (W'.append Rw))) *ᵥ x) E :=
  (paper_1s_equivalence_on_the_occupants_runs_is_the_same_reading_at_every_number_and_effect hn _ _).1
    (on_the_occupants_runs_the_equivalence_is_kept_before_and_after Lw Rw W W'
      ((paper_1s_equivalence_on_the_occupants_runs_is_the_same_reading_at_every_number_and_effect hn W W').2 h))

/-- 5. **The null ideal on runs.** -/
theorem the_differences_of_equivalent_runs_span_what_every_run_keeps_on_either_side (hn : 0 < n)
    (X : Matrix (Fin n) (Fin n) GaussianInt)
    (hX : X ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
      (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'})
    (s p : List (RMove n)) :
    ractZ s * X * ractZ p ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
      (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} := by
  induction hX using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨w, w', h, rfl⟩ := hD
    obtain ⟨c, hc, hw⟩ := (two_runs_told_apart_on_tallies hn _ _).1 h
    apply Submodule.subset_span
    refine ⟨s ++ w ++ p, s ++ w' ++ p, ?_, ?_⟩
    · apply (two_runs_told_apart_on_tallies hn _ _).2
      refine ⟨c, hc, ?_⟩
      rw [ractZ_append, ractZ_append, ractZ_append, ractZ_append, hw, Matrix.mul_smul, Matrix.smul_mul]
    · rw [ractZ_append, ractZ_append, ractZ_append, ractZ_append, Matrix.mul_sub, Matrix.sub_mul]
  | zero => simp
  | add A B _ _ hA hB =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ hA hB
  | smul k A _ hA =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ k hA

end APFSib.CongruenceOnTallies
