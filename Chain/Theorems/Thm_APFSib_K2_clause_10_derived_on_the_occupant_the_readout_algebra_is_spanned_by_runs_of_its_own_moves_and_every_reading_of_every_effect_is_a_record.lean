/-
APF Foundation Ledger — theorem node (Sib, K2 pass 8, 2026-12-10; not gated, not reviewed)
name: APFSib_K2_clause_10_derived_on_the_occupant_the_readout_algebra_is_spanned_by_runs_of_its_own_moves_and_every_reading_of_every_effect_is_a_record
title: K2's clause 10 derived on the occupant, formally: the readout algebra is spanned by runs of its own moves, and every reading of every effect satisfies the supplied phase-record predicate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 21:31 ("Derive 1 and 2"): derive clause 10, physical readout realization.
 Under the ruling of 21:24 and 21:26 (the carrier is the raw form of the occupant; K2's readout algebra is read on
 the raw form, records its phase-blind shadow), record 144 and record 153. Built on K2 pass 6 and pass 7.
status: PROVED (standard axioms). On the place's number on n held rings.
statement: (5) Every matrix on the raw form is a real combination of runs of the occupant's own moves: products of
 one-ring knocks and heading turns. (6) Clause 10 on the occupant, formally: that, and every state's reading of
 every effect satisfies the master's supplied PhaseRecord predicate (a common phase leaves it unchanged).
note: What is realized. The readout algebra is the real span of the occupant's own runs acting on its raw form,
 and what is read of it satisfies the supplied PhaseRecord predicate. Corrected 2026-12-11 (Auditor 066, 068):
 "record" in this file's name, title and declaration names means that predicate. Record 153 says records ignore a
 common phase; it does not say every phase-invariant proposition is a physically acquired record, and the
 master's PhaseRecord header says equality with kept records is not shown. Not shown here: any recording
 procedure, an original admitted word, or a whole bill; a linear span is not an executed superposition of
 procedures; no single effect off the diagonal is carried out by one procedure ending in a record (every run's
 matrix is monomial, so a run then a reading of which ring is marked reaches only the size on each ring).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_under_record_144_the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice_so_the_ring_knocks_and_heading_turns_generate_every_complex_map
import Theorems.Thm_APFSib_K2_clause_10_under_record_153_every_states_reading_of_every_effect_is_a_record_of_the_number_and_numbers_records_read_alike_give_every_reading_alike
import Mathlib.RingTheory.Adjoin.Basic

set_option autoImplicit false

namespace APFSib.HeadingTurn

open APFOccupant.RingWords Matrix Complex

variable {n : ℕ}

/-- **5.** Every matrix on the raw form is a real combination of runs of the occupant's own moves: products of
one-ring knocks and heading turns (record 144). -/
theorem every_matrix_is_a_real_combination_of_runs_of_the_occupants_own_moves :
    Submodule.span ℝ ((Submonoid.closure (Set.range (D (n := n)) ∪
      Set.range (fun p : Fin n × Fin n => headTurn p.1 p.2))) : Set (Matrix (Fin n) (Fin n) ℂ)) = ⊤ := by
  rw [← Algebra.adjoin_eq_span]
  have := the_knocks_and_heading_turns_generate_every_complex_map (n := n)
  rw [eq_top_iff] at this ⊢
  intro M _
  exact (Subalgebra.mem_toSubmodule _).mpr (this trivial)

/-- **6. Clause 10, derived on the occupant.** The readout algebra on the raw form is realized by the
occupant's own moves (item 5), and every state's reading of every effect in it satisfies the supplied
PhaseRecord predicate (formal; not shown to be a kept record). -/
theorem clause_10_on_the_occupant :
    Submodule.span ℝ ((Submonoid.closure (Set.range (D (n := n)) ∪
      Set.range (fun p : Fin n × Fin n => headTurn p.1 p.2))) : Set (Matrix (Fin n) (Fin n) ℂ)) = ⊤ ∧
    ∀ (E : Matrix (Fin n) (Fin n) ℂ) (t : ℝ),
      APFOccupant.Records.PhaseRecord
        (fun x : APFOccupant.Records.X n => APFSib.K2Readout.state (toCN x) E = t) :=
  ⟨every_matrix_is_a_real_combination_of_runs_of_the_occupants_own_moves,
    APFSib.K2Readout.every_states_reading_of_every_effect_is_a_record⟩

end APFSib.HeadingTurn
