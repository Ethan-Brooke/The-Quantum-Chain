/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_K2_ends_on_tallies_with_clause_5_beside_them_offered_in_place_of_row_918s_end
title: The K2 ends on tallies with clause 5 beside them, offered in place of row 918's end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 18:33 Pacific: "lets follow up on clause 5". Auditor 193A on Sib 536 (row 2226):
 statement 2 passes; keep row 918 and defer the end swap, because Paper 5 Supplement Definition 14.1 asks agreement of
 definedness for every admissible preparation and terminal test and agreement of every scalar ledger score, and the
 instantiation still needs a demonstration that those tests and scores are exhausted or reflected on the proposed
 sector. Offered for the end swap the Auditor deferred; it reaches the same 29 definitions as row 918's end.
status: PROVED (standard axioms).
statement: in words. Row 918's end, word for word; then clause 5 for any preparations and readouts and for any
 two-ended scores; the two reflections (row 918's relation; equal maps); and the null ideal on row 918's relation, one
 minus i times the runs' span.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_clause_5s_null_ideal_on_the_occupants_runs_is_one_minus_i_times_their_span_and_two_is_the_least_factor_that_keeps_it_under_every_map

set_option autoImplicit false

namespace APFSib.K2EndWithClauseFive

open APFOccupant.RingWordsSpread APFSib.K2Readout APFSib.K2OnTallies APFSib.ClauseFiveOnTheSector APFSib.ClauseFiveNullIdeal Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- **K2's ends on tallies, with clause 5 beside them.** Row 918's end, word for word, then clause 5: for any
numbers prepared and any effects read (or any two-ended scores, if those are among the completed scores), agreement
on every completed experiment is kept before and after every run; with every number and effect it is row 918's
relation; and its differences are one minus i times the runs' span. -/
theorem the_K2_ends_on_tallies_with_clause_5 (hn : 0 < n) :
    (((∀ X : Matrix (Fin n) (Fin n) GaussianInt, (∀ x y, scoreZ x y X = 0) ↔ X = 0) ∧
      (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) ∧
      (∀ w : List (RMove n), (ractZ w)ᴴ = ractZ (rwalkBack w)) ∧
      (∀ c : GaussianInt, c ≠ 0 → ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readQ (c • x) E = readQ x E)) ∧
    (∀ w w' : List (RMove n), (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ↔
      ∃ c : GaussianInt, star c * c = 1 ∧ ractZ w = c • ractZ w') ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readZ x E = sizeZ x) → E = 1) ∧
    (∀ x : Fin n → GaussianInt, x ≠ 0 → readQ x 1 = 1) ∧
    (∀ (E : Matrix (Fin n) (Fin n) GaussianInt) (t : ℤ),
      APFOccupant.Records.PhaseRecord (fun x : APFOccupant.Records.X n => readZ x E = t)) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt,
      (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readZ x A) ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x) →
      (E.map GaussianInt.toComplex).PosSemidef ∧ ((1 - E).map GaussianInt.toComplex).PosSemidef) ∧
    (∀ (s : Finset ℕ) (E : ℕ → Matrix (Fin n) (Fin n) GaussianInt), (∀ k ∈ s, (E k)ᴴ = E k) →
      ∑ k ∈ s, E k = 1 → (∀ k ∈ s, ∀ x, 0 ≤ readZ x (E k)) →
      ∀ k ∈ s, ((E k).map GaussianInt.toComplex).PosSemidef ∧
        ((1 - E k).map GaussianInt.toComplex).PosSemidef)) ∧
    -- clause 5, any preparations and readouts
    (∀ (X0 : Set (Fin n → GaussianInt)) (E0 : Set (Matrix (Fin n) (Fin n) GaussianInt)) (w w' : List (RMove n)),
      (∀ s p, ∀ x ∈ X0, ∀ E ∈ E0, readZ (ractZ (s ++ w ++ p) *ᵥ x) E = readZ (ractZ (s ++ w' ++ p) *ᵥ x) E) →
      ∀ a b : List (RMove n), ∀ s p, ∀ x ∈ X0, ∀ E ∈ E0,
        readZ (ractZ (s ++ (a ++ w ++ b) ++ p) *ᵥ x) E = readZ (ractZ (s ++ (a ++ w' ++ b) ++ p) *ᵥ x) E) ∧
    -- clause 5, any two-ended scores
    (∀ (X0 Y0 : Set (Fin n → GaussianInt)) (w w' : List (RMove n)),
      (∀ s p, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y (ractZ (s ++ w ++ p)) = scoreZ x y (ractZ (s ++ w' ++ p))) →
      ∀ a b : List (RMove n), ∀ s p, ∀ x ∈ X0, ∀ y ∈ Y0,
        scoreZ x y (ractZ (s ++ (a ++ w ++ b) ++ p)) = scoreZ x y (ractZ (s ++ (a ++ w' ++ b) ++ p))) ∧
    -- reflected: every number and effect gives row 918's relation; every two-ended score gives equal maps
    (∀ w w' : List (RMove n),
      (∀ s p (x : Fin n → GaussianInt) E, readZ (ractZ (s ++ w ++ p) *ᵥ x) E = readZ (ractZ (s ++ w' ++ p) *ᵥ x) E) ↔
        ∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧
    (∀ w w' : List (RMove n),
      (∀ s p (x y : Fin n → GaussianInt), scoreZ x y (ractZ (s ++ w ++ p)) = scoreZ x y (ractZ (s ++ w' ++ p))) ↔
        ractZ w = ractZ w') ∧
    -- the null ideal on row 918's relation
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt,
      X ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
        (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} ↔
      ∃ Y ∈ Submodule.span ℤ (Set.range (ractZ (n := n))), X = (⟨1, -1⟩ : GaussianInt) • Y) :=
  ⟨the_K2_ends_on_tallies hn,
    fun X0 E0 w w' h a b => clause_5_for_any_preparations_and_readouts X0 E0 w w' h a b,
    fun X0 Y0 w w' h a b => clause_5_for_any_two_ended_scores X0 Y0 w w' h a b,
    with_every_number_and_effect_the_completed_experiments_give_row_918s_relation,
    with_every_two_ended_score_the_runs_are_equal_maps,
    fun X => ⟨every_difference_of_equivalent_runs_is_one_minus_i_times_the_runs_span hn X,
      fun ⟨Y, hY, e⟩ => e ▸ one_minus_i_times_the_runs_span_is_a_difference_of_equivalent_runs Y hY⟩⟩

end APFSib.K2EndWithClauseFive
