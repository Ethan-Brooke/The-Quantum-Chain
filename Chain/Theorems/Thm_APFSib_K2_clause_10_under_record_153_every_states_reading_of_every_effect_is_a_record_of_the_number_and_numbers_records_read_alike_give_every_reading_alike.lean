/-
APF Foundation Ledger — theorem node (Sib, K2 readout pass 6, 2026-12-10; not gated, not reviewed)
name: APFSib_K2_clause_10_under_record_153_every_states_reading_of_every_effect_is_a_record_of_the_number_and_numbers_records_read_alike_give_every_reading_alike
title: K2's clause 10, formally: every state's reading of every effect satisfies the supplied phase-record predicate, and numbers that all such predicates read alike give every reading alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 21:20 ("Try 542"), on clause 10, physical readout realization. Row 542 (a
 family is its members superposed, its number the sum of its members') gives superposed numbers; record 153
 (a record of the number is a proposition a common phase leaves unchanged; side pass 16's PhaseRecord on the
 master). Built on K2 readout passes 1 to 5.
status: PROVED (standard axioms). On the place's number on n held rings, read in the complex numbers.
statement: (1) For every effect E and every value t, "the state at the number reads E as t" is a record of the
 number in the sense of the master's supplied PhaseRecord predicate: the common knock leaves it unchanged. (2) So
 two numbers that every such predicate reads alike give every state reading of every effect alike, the effects
 off the diagonal included.
note: What it gives clause 10, formally. Every effect's reading at a number satisfies the supplied PhaseRecord
 predicate, cross terms between rings included. Corrected 2026-12-11 (Auditor 066, 068): this earlier said the
 physical identification rests on record 153, that any proposition a common phase leaves unchanged is a record.
 That attribution is withdrawn. Record 153 says records ignore a common phase; it does not state the converse,
 and the master's PhaseRecord header says equality with kept records is not shown. "Record" in this file's name
 and declaration names means the predicate. No recording procedure, original admitted word or whole bill is
 here. Not shown: the
 converse of (2), that numbers every state reads alike are records-alike; nor that runs with a ring readout
 alone reach these readings (they reach only the moduli per ring).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_clause_11_on_n_rings_states_determine_the_order_an_effect_every_state_reads_between_nought_and_its_size_lies_between_nought_and_the_unit_and_measurements_are_sound
import Theorems.Thm_APFOccupant_under_the_Paper_5_route_readout_equivalence_by_records_is_equality_up_to_a_common_phase_every_word_commutes_with_the_quarter_turn

set_option autoImplicit false

namespace APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix Complex

variable {n : ℕ}

lemma toCN_iG_smul (x : Fin n → GaussianInt) :
    toCN (APFOccupant.Records.iG • x) = I • toCN x := by
  funext k
  simp only [toCN, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [show ((APFOccupant.Records.iG : GaussianInt) : ℂ) = I from iG_coe]


/-- **1.** Every state's reading of every effect satisfies the supplied PhaseRecord predicate on the place's
number: whatever it reads, the common knock leaves it unchanged. -/
theorem every_states_reading_of_every_effect_is_a_record (E : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    APFOccupant.Records.PhaseRecord (fun x : APFOccupant.Records.X n => state (toCN x) E = t) := by
  intro x
  simp only
  rw [toCN_iG_smul, show state (I • toCN x) = state (toCN x) from state_smul_unit I (by simp) _]

/-- **2.** Two numbers that every supplied phase-record predicate reads
alike give every state reading of every effect alike. -/
theorem numbers_records_read_alike_give_every_reading_alike (a b : APFOccupant.Records.X n)
    (h : ∀ r, APFOccupant.Records.PhaseRecord r → (r a ↔ r b)) (E : Matrix (Fin n) (Fin n) ℂ) :
    state (toCN a) E = state (toCN b) E := by
  have := (h _ (every_states_reading_of_every_effect_is_a_record E (state (toCN a) E))).mp rfl
  exact this.symm

end APFSib.K2Readout
