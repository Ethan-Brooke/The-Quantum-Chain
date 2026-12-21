/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; research, record 196)
name: APFBuilder_B06_and_K1_occupant_first_the_kept_records_give_the_bill_and_K1s_table_the_own_record_gives_K1_and_the_bill_is_the_tables_form_exactly_when_no_kept_record_is_joint
title: B06 and K1, occupant first: the kept records give the bill and K1's table; the own record gives K1; and the
 bill is the table's form exactly when no kept record is joint
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Record 238, call 4 (a), the author to this seat 2026-12-21 12:16 Pacific ("Yes, ruled as advised"): the
 builder writes Void's occupant-first working draft of B06 and K1 against revision 2026-12-20.1, drafting only. The
 author 12:29 ("The k1 draft could help, proceed") and 12:41 ("Let's get this fully wired up"). Void's request of
 11:44: start with which records the process keeps and which distinctions share each record; the per-record tariff
 gives the bill and the shared records give the K1 table. Used: row 330's forms of B06's record sentences (Draws,
 EveryRecordIsOfAFamily, cost, PaysEpsilon); the master's K1 score on the book (partyScore_book,
 partyScore_book_meets_K1, Thm_APFPaper5_K1_party_score) and its form (atomTable_form). The Closet's builder/575
 is this file's research copy, with the forms restated.
status: RESEARCH. Theorems on row 330's forms and the master's K1 definitions; no definitions.
statement: The occupant's step g keeps the records keeps g; each record r is of the distinctions of r (row 330's
 EveryRecordIsOfAFamily). The book lists d against r when d is in of r, and every kept record costs epsilon (row
 330's cost and PaysEpsilon); a record not kept weighs nothing. Under the book's rule, shared or joint record by
 record:
 1. K1's score of two distinctions is epsilon times the number of kept records both are of.
 2. The table's form on the all-ones vector is the sum over kept records of epsilon times the square of the number
    of distinctions the record is of; the bill (row 330's cost) is the sum over kept records of epsilon.
 3. With row 330's record sentences, every distinction drawn by g, and epsilon positive, the score meets K1's typed
    conditions (bilinear, with a faithful nonnegative diagonal): each distinction's own record is of it alone.
 4. Each distinction's own record, kept, puts at least epsilon on its diagonal.
 5. With every kept record of some distinction, the bill never exceeds the table's form on the all-ones vector.
 6. With epsilon positive, they are equal exactly when no kept record is of two or more distinctions.
 7. With no kept record of two or more distinctions, the score is nought off the diagonal.
 8. Control: one kept record of two distinctions bills epsilon; the form on the all-ones vector is four epsilon;
    the score of the two is epsilon.
note: The bill and K1's table are two readings of one structure, which records are kept and which distinctions
 each is of: the bill counts each kept record once, the table once for each ordered pair of its parties, so K1's
 off-diagonal entries are the joint records. Statement 3 needs no support-novelty and no sufficiency ruling (the
 older route, K1_of_occupant_statement, uses both); it rests on row 330's typings, which row 330 does not certify.
 Not shown: that K1's records are record 153's; that the outputs of held rings are distinctions in this sense; any
 discharge of K1. No count change is claimed. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K1_party_score
import Definitions.Def_APFB06_ProposedFormsOfB06sRecordSentencesAndTheBasementsLastSentenceAtRevision20261128AndAControlContextWhoseStepsCarryANumber
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFBuilder.OccupantFirstK1

open APFPaper5.K1 APFB06.FormsAtRevision1128

variable {D : Type*} [Fintype D] [DecidableEq D] {Rec : Type*} [Fintype Rec] [DecidableEq Rec] {G : Type*}

/-- 1. K1's score of two distinctions is epsilon times the number of kept records both are of. -/
theorem the_score_counts_the_kept_records_both_are_of (eps : ℚ) (keeps : G → Finset Rec) (g : G)
    (of : Rec → Finset D) (joint : Rec → Bool) (i j : D) :
    partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint) i j =
      (eps : ℝ) * ((keeps g).filter fun a => i ∈ of a ∧ j ∈ of a).card := by
  rw [partyScore_book]
  unfold atomTable
  have h : ∀ a : Rec, (if a ∈ keeps g then (eps : ℝ) else 0) *
      (ind (decide (i ∈ of a)) * ind (decide (j ∈ of a))) =
      if a ∈ (keeps g).filter (fun a => i ∈ of a ∧ j ∈ of a) then (eps : ℝ) else 0 := by
    intro a
    by_cases hK : a ∈ keeps g <;> by_cases hi : i ∈ of a <;> by_cases hj : j ∈ of a <;>
      simp [ind, hK, hi, hj, Finset.mem_filter]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- 2. The table's form on the all-ones vector: epsilon times the square of each kept record's number of
distinctions, summed over the kept records. -/
theorem the_form_on_all_ones (eps : ℚ) (keeps : G → Finset Rec) (g : G) (of : Rec → Finset D)
    (joint : Rec → Bool) :
    tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint)) (fun _ => 1) (fun _ => 1) =
      ∑ a ∈ keeps g, (eps : ℝ) * ((of a).card : ℝ) ^ 2 := by
  rw [partyScore_book, atomTable_form]
  have hrow : ∀ a : Rec, (∑ i : D, (fun _ => (1 : ℝ)) i * ind (decide (i ∈ of a))) = (of a).card := by
    intro a
    simp only [one_mul, ind, decide_eq_true_eq]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [hrow]
  have h : ∀ a : Rec, (if a ∈ keeps g then (eps : ℝ) else 0) * ((of a).card : ℝ) ^ 2 =
      if a ∈ keeps g then (eps : ℝ) * ((of a).card : ℝ) ^ 2 else 0 := by
    intro a
    split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

omit [Fintype Rec] [DecidableEq Rec] in
/-- 2. The bill, row 330's cost, is epsilon summed over the kept records. -/
theorem the_bill_as_a_sum (eps : ℚ) (keeps : G → Finset Rec) (g : G) :
    ((cost eps keeps g : ℚ) : ℝ) = ∑ _a ∈ keeps g, (eps : ℝ) := by
  unfold cost
  rw [Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- 3. **The record sentences give K1.** With row 330's record sentences, every distinction drawn by the step,
and epsilon positive, K1's score on the kept records is bilinear with a faithful nonnegative diagonal. -/
theorem the_record_sentences_give_K1 (eps : ℚ) (heps : PaysEpsilon eps) (recOf : D → Rec)
    (of : Rec → Finset D) (hfam : EveryRecordIsOfAFamily recOf of) (keeps : G → Finset Rec) (g : G)
    (hdraw : ∀ d, Draws recOf keeps g d) (joint : Rec → Bool) :
    IsBilinear (VP := D → ℝ) (VE := D → ℝ)
        (tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
          (keepsB (fun d a => decide (d ∈ of a)) joint))) ∧
      FaithfulNonnegDiagonal
        (tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
          (keepsB (fun d a => decide (d ∈ of a)) joint)))
        (LinearEquiv.refl ℝ (D → ℝ)) := by
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  refine partyScore_book_meets_K1 _ (fun a => ?_) _ joint (fun i => ⟨recOf i, ?_, fun j => ?_⟩)
  · split_ifs
    · exact hpos.le
    · exact le_refl 0
  · have hi : recOf i ∈ keeps g := hdraw i
    simp only [hi, if_true]
    exact hpos
  · rw [hfam.1 i]
    simp

/-- 4. A distinction's own record, kept, puts at least epsilon on its diagonal. -/
theorem the_own_record_puts_epsilon_on_the_diagonal (eps : ℚ) (heps : PaysEpsilon eps) (recOf : D → Rec)
    (of : Rec → Finset D) (hfam : EveryRecordIsOfAFamily recOf of) (keeps : G → Finset Rec) (g : G)
    (joint : Rec → Bool) (d : D) (hd : Draws recOf keeps g d) :
    (eps : ℝ) ≤ partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint) d d := by
  rw [the_score_counts_the_kept_records_both_are_of]
  have hmem : recOf d ∈ (keeps g).filter fun a => d ∈ of a ∧ d ∈ of a := by
    rw [Finset.mem_filter, hfam.1 d]
    exact ⟨hd, Finset.mem_singleton_self d, Finset.mem_singleton_self d⟩
  have h1 : (1 : ℝ) ≤ (((keeps g).filter fun a => d ∈ of a ∧ d ∈ of a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  nlinarith

/-- 5. **Bill against table.** With every kept record of some distinction, the bill never exceeds the table's
form on the all-ones vector. -/
theorem the_bill_never_exceeds_the_tables_form (eps : ℚ) (heps : 0 ≤ eps) (keeps : G → Finset Rec) (g : G)
    (of : Rec → Finset D) (hne : ∀ a ∈ keeps g, (of a).Nonempty) (joint : Rec → Bool) :
    ((cost eps keeps g : ℚ) : ℝ) ≤
      tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint)) (fun _ => 1) (fun _ => 1) := by
  rw [the_bill_as_a_sum, the_form_on_all_ones]
  have he : (0 : ℝ) ≤ eps := by exact_mod_cast heps
  apply Finset.sum_le_sum
  intro a ha
  have h1 : (1 : ℝ) ≤ (of a).card := by exact_mod_cast (hne a ha).card_pos
  have hsq : (1 : ℝ) ≤ ((of a).card : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hsq he
  linarith

/-- 6. With epsilon positive, the bill is the table's form on the all-ones vector exactly when no kept record is
of two or more distinctions. -/
theorem the_bill_is_the_tables_form_exactly_when_no_kept_record_is_joint (eps : ℚ) (heps : PaysEpsilon eps)
    (keeps : G → Finset Rec) (g : G) (of : Rec → Finset D) (hne : ∀ a ∈ keeps g, (of a).Nonempty)
    (joint : Rec → Bool) :
    ((cost eps keeps g : ℚ) : ℝ) =
        tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
          (keepsB (fun d a => decide (d ∈ of a)) joint)) (fun _ => 1) (fun _ => 1) ↔
      ∀ a ∈ keeps g, (of a).card = 1 := by
  rw [the_bill_as_a_sum, the_form_on_all_ones]
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  have hnn : ∀ a ∈ keeps g, 0 ≤ (eps : ℝ) * ((of a).card : ℝ) ^ 2 - (eps : ℝ) := by
    intro a ha
    have h1 : (1 : ℝ) ≤ (of a).card := by exact_mod_cast (hne a ha).card_pos
    have hsq : (1 : ℝ) ≤ ((of a).card : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq hpos.le
    linarith
  constructor
  · intro h
    have hz : ∑ a ∈ keeps g, ((eps : ℝ) * ((of a).card : ℝ) ^ 2 - (eps : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    intro a ha
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz a ha
    have h1 : (1 : ℝ) ≤ (of a).card := by exact_mod_cast (hne a ha).card_pos
    have hsq : ((of a).card : ℝ) ^ 2 = 1 := by
      have : (eps : ℝ) * (((of a).card : ℝ) ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hpos.ne'
      · linarith
    have hc : ((of a).card : ℝ) = 1 := by nlinarith
    exact_mod_cast hc
  · intro h
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [h a ha]
    simp

/-- 7. With no kept record of two or more distinctions, K1's score is nought off the diagonal. -/
theorem with_no_joint_record_the_score_is_nought_off_the_diagonal (eps : ℚ) (keeps : G → Finset Rec) (g : G)
    (of : Rec → Finset D) (h : ∀ a ∈ keeps g, (of a).card = 1) (joint : Rec → Bool) (i j : D)
    (hij : i ≠ j) :
    partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint) i j = 0 := by
  rw [the_score_counts_the_kept_records_both_are_of]
  have hempty : ((keeps g).filter fun a => i ∈ of a ∧ j ∈ of a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro a ha ⟨hi, hj⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (h a ha)
    rw [hb, Finset.mem_singleton] at hi hj
    exact hij (hi.trans hj.symm)
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- 8. Control: one kept record of two distinctions. The bill is epsilon, the form on the all-ones vector four
epsilon, and the score of the two distinctions epsilon. -/
theorem control_one_kept_record_of_two_distinctions (eps : ℚ) (joint : Unit → Bool) :
    ((cost eps (fun _ : Unit => ({()} : Finset Unit)) () : ℚ) : ℝ) = eps ∧
      tableForm (partyScore (fun a => if a ∈ ({()} : Finset Unit) then (eps : ℝ) else 0)
          (keepsB (fun (d : Bool) (_a : Unit) => decide (d ∈ (Finset.univ : Finset Bool))) joint))
          (fun _ => 1) (fun _ => 1) = 4 * eps ∧
      partyScore (fun a => if a ∈ ({()} : Finset Unit) then (eps : ℝ) else 0)
          (keepsB (fun (d : Bool) (_a : Unit) => decide (d ∈ (Finset.univ : Finset Bool))) joint) true false =
        eps := by
  refine ⟨?_, ?_, ?_⟩
  · rw [the_bill_as_a_sum]
    simp
  · rw [the_form_on_all_ones (G := Unit) eps (fun _ => ({()} : Finset Unit)) () (fun _ => Finset.univ) joint]
    simp only [Finset.sum_singleton, Finset.card_univ, Fintype.card_bool]
    norm_num
    ring
  · rw [the_score_counts_the_kept_records_both_are_of (G := Unit) eps (fun _ => ({()} : Finset Unit)) ()
      (fun _ => Finset.univ) joint]
    simp

end APFBuilder.OccupantFirstK1
