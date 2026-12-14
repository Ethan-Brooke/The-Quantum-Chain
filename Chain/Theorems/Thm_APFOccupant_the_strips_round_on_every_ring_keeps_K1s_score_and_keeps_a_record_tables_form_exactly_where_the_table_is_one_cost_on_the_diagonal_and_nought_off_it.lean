/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_the_strips_round_on_every_ring_keeps_K1s_score_and_keeps_a_record_tables_form_exactly_where_the_table_is_one_cost_on_the_diagonal_and_nought_off_it
title: The strip's round on every ring keeps K1's score, and keeps a record table's form exactly where the table is
 one cost on the diagonal and nought off it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's paste to this seat, 2026-12-12 11:42 Pacific, of Sib's team tracker: B4, R 179's clause 2
 (the strip's round keeps K1's table; NOTE pass 607 §2, left untyped there, as Auditor 125 notes), waiting on the
 builder, with the Seeker's 141 candidate sent for the builder's assembly. The proofs are the Seeker's
 (Closet 5621b29, seeker/141/src/table/RoundTable141.lean), assembled in master form by this seat: names, header,
 definitions moved to their own file, one private lemma made public. Drawn on: pass 605 (row 890); row 454's knock
 on a place's two outputs; Sib's K1 end on n rings and K1 on records on n rings (Closet 05cbd6b and f98e77c, in
 intake, not landed; pass 618).
status: PROVED as stated, about SUPPLIED definitions. Nothing is derived from the inputs beyond what is stated.
statement:
 1. Row 454's knock on a place's two outputs, read on their signed marks, is pass 605's round; and it keeps a
    table of the outputs exactly when the table treats the two outputs alike.
 2. The round on every ring, read as numbers, is the common knock: multiplication by i on every ring.
 3. So it keeps K1's score of a test on a preparation, and the reading across the common knock.
 4. It keeps the form of a record table that is some c on the diagonal and nought off it.
 5. At one cost, where no record has two outputs and each output has k records, it keeps the record form.
 6. With each output's own record at one cost, it keeps the record form.
 7. The record form on one ring, written out in its four entries.
 8. One record of unit cost shared by both outputs reads 4 before the round and 0 after: the round does not keep
    every record table.
 9. On one ring the round keeps the record form for every pair exactly when the table is some c on the diagonal
    and nought off it.
note: What it shows: R 179's clause 2 holds of the strip's round for K1's score, and for a record table exactly
 where Sib's K1 on records reads the score (her row-393 condition). Statement 8 shows the condition is needed: an
 unsigned table (statement 1) and the signed round differ. It does not show clause 2 for every hold, or that the
 occupant's records are such a table (record 153).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsRoundTakenOnEveryRingInCommonAndAPairOfRealsReadAsOneComplexNumber
import Theorems.Thm_APFPaper5_K2_the_knock_rearranges_a_places_two_outputs_by_a_permutation_with_one_turned_over_keeps_the_table_that_treats_them_alike_and_comes_back_in_four_so_it_is_a_hold
import Theorems.Thm_APFSib_K1s_end_on_n_rings_the_occupants_score_of_a_test_on_a_preparation_meets_K1s_three_hypotheses_and_with_the_reading_across_the_common_knock_is_its_hermitian_product
import Theorems.Thm_APFSib_K1_on_records_on_n_rings_K1s_table_on_records_reads_the_score_exactly_when_no_record_has_two_outputs_and_each_has_equally_many_and_never_reads_the_knock

set_option autoImplicit false

namespace APFOccupant.RoundAndKOnesTable

open APFOccupant.StripForm (round)
open APFSib.K1OnNRings APFSib.K1OnRecords APFPaper5.K1
open Matrix Complex

variable {n : ℕ}

/-- 1. Row 454's knock on a place's two outputs, read on their signed marks, is the round; and it keeps a table of
the outputs exactly when the table treats them alike. -/
theorem the_knock_on_the_signed_marks_is_the_round_and_keeps_a_table_exactly_when_it_treats_the_outputs_alike
    (a b : Bool) (G : Bool → Bool → ℝ) :
    APFOccupant.StripForm.round (APFMark.Inside.signZ a, APFMark.Inside.signZ b) =
      (APFMark.Inside.signZ (!b), APFMark.Inside.signZ a) ∧
    (APFPaper5.K2.KeepsTable G (Equiv.swap true false : Bool → Bool) ↔
      G true true = G false false ∧ G true false = G false true) := by
  constructor
  · cases a <;> cases b <;> rfl
  · exact APFPaper5.K2.TheKnockIsAHold.the_knock_keeps_a_table_exactly_when_the_table_treats_the_two_outputs_alike G

/-- 2. The round on every ring, read as numbers, is the common knock. -/
theorem the_round_on_every_ring_is_the_common_knock (s : Fin n → ℝ × ℝ) :
    asNumber (roundInCommon s) = commonKnock n *ᵥ asNumber s := by
  rw [the_common_knock_is_i, smul_mulVec, one_mulVec]
  funext j
  apply Complex.ext <;> simp [asNumber, roundInCommon, APFOccupant.StripForm.round,
    APFOccupant.StripForm.reenter, APFOccupant.StripForm.crossOne, Complex.mul_re, Complex.mul_im]

/-- 3. So the round keeps K1's score and the reading across the common knock. -/
theorem the_round_keeps_the_score_and_the_reading_across_the_knock (e p : Fin n → ℝ × ℝ) :
    score (asNumber (roundInCommon e)) (asNumber (roundInCommon p)) = score (asNumber e) (asNumber p) ∧
    acrossKnock (asNumber (roundInCommon e)) (asNumber (roundInCommon p)) =
      acrossKnock (asNumber e) (asNumber p) := by
  rw [the_round_on_every_ring_is_the_common_knock, the_round_on_every_ring_is_the_common_knock]
  exact ⟨every_run_keeps_the_score _ _ _, every_run_keeps_the_reading_across_the_knock _ _ _⟩

/-- 4. The round keeps the form of a record table that is c on the diagonal and nought off it. -/
theorem the_round_keeps_a_record_form_whose_table_is_c_on_the_diagonal_and_nought_off_it
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool)
    (c : ℝ) (h : ∀ i j, atomTable w mark i j = if i = j then c else 0)
    (e p : Fin n → ℝ × ℝ) :
    recordForm w mark (asNumber (roundInCommon e)) (asNumber (roundInCommon p)) =
      recordForm w mark (asNumber e) (asNumber p) := by
  have hh := (the_record_form_is_c_times_the_score_exactly_when_K1s_table_is_c_on_the_diagonal_and_nought_off_it
    w mark c).2 h
  rw [hh, hh]
  exact congrArg (c * ·) (the_round_keeps_the_score_and_the_reading_across_the_knock e p).1

/-- 5. At one cost, with no record of two outputs and k records at each output, the round keeps the record form. -/
theorem at_one_cost_with_no_record_of_two_outputs_and_k_at_each_the_round_keeps_the_record_form
    {W : Type*} [Fintype W] (w : W → ℝ) (eps : ℝ) (he : 0 < eps)
    (hw : ∀ a, w a = eps) (mark : Fin n × Bool → W → Bool) (k : ℕ)
    (h1 : ∀ a, ∀ i j, i ≠ j → mark i a = true → mark j a = true → False)
    (hk : ∀ i, (Finset.univ.filter fun a => mark i a = true).card = k)
    (e p : Fin n → ℝ × ℝ) :
    recordForm w mark (asNumber (roundInCommon e)) (asNumber (roundInCommon p)) =
      recordForm w mark (asNumber e) (asNumber p) := by
  have hh := (at_one_cost_the_record_form_is_k_times_the_cost_times_the_score_exactly_when_no_record_has_two_outputs_and_each_has_k
    w eps he hw mark k).2 ⟨h1, hk⟩
  rw [hh, hh]
  exact congrArg (eps * (k : ℝ) * ·) (the_round_keeps_the_score_and_the_reading_across_the_knock e p).1

/-- 6. With each output's own record at one cost, the round keeps the record form. -/
theorem with_each_outputs_own_record_at_one_cost_the_round_keeps_the_record_form
    {W : Type*} [Fintype W] [DecidableEq W] (w : W → ℝ)
    (mark : Fin n × Bool → W → Bool) (own : Fin n × Bool → W) (hi : Function.Injective own)
    (hm : ∀ i a, mark i a = true ↔ a = own i) (eps : ℝ) (hc : ∀ i, w (own i) = eps)
    (e p : Fin n → ℝ × ℝ) :
    recordForm w mark (asNumber (roundInCommon e)) (asNumber (roundInCommon p)) =
      recordForm w mark (asNumber e) (asNumber p) := by
  apply the_round_keeps_a_record_form_whose_table_is_c_on_the_diagonal_and_nought_off_it w mark eps _ e p
  intro i j
  rw [APFSib.K1sTableOfOwnRecords.K1s_table_of_own_records_is_each_records_cost_on_the_diagonal_and_nought_off_it
    w mark own hi hm i j, hc i]

/-- 7. The record form on one ring, written out in its four entries. -/
theorem the_record_form_on_one_ring_in_its_four_entries {W : Type*} [Fintype W] (w : W → ℝ)
    (mark : Fin 1 × Bool → W → Bool) (x y : ℝ × ℝ) :
    recordForm w mark (asNumber fun _ => x) (asNumber fun _ => y) =
      x.1 * atomTable w mark (0, false) (0, false) * y.1 +
      x.1 * atomTable w mark (0, false) (0, true) * y.2 +
      x.2 * atomTable w mark (0, true) (0, false) * y.1 +
      x.2 * atomTable w mark (0, true) (0, true) * y.2 := by
  simp [recordForm, tableForm, outCoord, asNumber, Fintype.sum_prod_type]
  ring

/-- 8. One record of unit cost shared by both outputs reads 4 before the round and 0 after. -/
theorem a_shared_record_of_unit_cost_reads_four_before_the_round_and_nought_after :
    let mark : Fin 1 × Bool → Unit → Bool := fun _ _ => true
    let w : Unit → ℝ := fun _ => 1
    let x : Fin 1 → ℝ × ℝ := fun _ => (1, 1)
    (∀ o q, atomTable w mark o q = 1) ∧
    recordForm w mark (asNumber x) (asNumber x) = 4 ∧
    recordForm w mark (asNumber (roundInCommon x)) (asNumber (roundInCommon x)) = 0 := by
  intro mark w x
  have ones (o q : Fin 1 × Bool) : atomTable w mark o q = 1 := by simp [atomTable, ind, mark, w]
  refine ⟨ones, ?_, ?_⟩
  · rw [show x = (fun _ => (1, 1)) from rfl, the_record_form_on_one_ring_in_its_four_entries]
    norm_num [ones]
  · rw [show roundInCommon x = (fun _ => (-1, 1)) from rfl, the_record_form_on_one_ring_in_its_four_entries]
    norm_num [ones]

/-- 9. On one ring the round keeps every record form exactly when the table is c on the diagonal and nought off
it. -/
theorem on_one_ring_the_round_keeps_the_record_form_exactly_when_the_table_is_c_on_the_diagonal_and_nought_off_it
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin 1 × Bool → W → Bool) :
    (∀ e p : Fin 1 → ℝ × ℝ, recordForm w mark (asNumber (roundInCommon e)) (asNumber (roundInCommon p)) =
      recordForm w mark (asNumber e) (asNumber p)) ↔
    ∃ c : ℝ, ∀ i j, atomTable w mark i j = if i = j then c else 0 := by
  constructor
  · intro inv
    let u : Fin 1 → ℝ × ℝ := fun _ => (1, 0)
    let v : Fin 1 → ℝ × ℝ := fun _ => (0, 1)
    have tu : roundInCommon u = v := by
      funext j; simp [u, v, roundInCommon, APFOccupant.StripForm.round,
        APFOccupant.StripForm.crossOne, APFOccupant.StripForm.reenter]
    have tv : roundInCommon v = (fun _ => (-1, 0)) := rfl
    have d := inv u u
    have o := inv u v
    rw [tu] at d o
    rw [tv] at o
    simp only [u, v, the_record_form_on_one_ring_in_its_four_entries, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, mul_neg] at d o
    have sym : atomTable w mark (0, false) (0, true) = atomTable w mark (0, true) (0, false) := by
      unfold atomTable
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm (ind _) (ind _)]
    have z : atomTable w mark (0, false) (0, true) = 0 := by linarith
    refine ⟨atomTable w mark (0, false) (0, false), ?_⟩
    rintro ⟨i, b⟩ ⟨j, b'⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b <;> cases b' <;> simp_all
  · rintro ⟨c, hc⟩ e p
    exact the_round_keeps_a_record_form_whose_table_is_c_on_the_diagonal_and_nought_off_it w mark c hc e p

end APFOccupant.RoundAndKOnesTable
