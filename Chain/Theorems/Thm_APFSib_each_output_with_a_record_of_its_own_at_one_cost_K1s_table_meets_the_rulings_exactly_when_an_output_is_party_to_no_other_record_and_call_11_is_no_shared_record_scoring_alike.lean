/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_each_output_with_a_record_of_its_own_at_one_cost_K1s_table_meets_the_rulings_exactly_when_an_output_is_party_to_no_other_record_and_call_11_is_no_shared_record_scoring_alike
title: With a record of its own for each output at one cost, K1's table meets the rulings exactly when an output
 is party to no other record; and call 11's use is: no shared record, scoring alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 22:26 Pacific: "Yes on the one question". The
 question, as put to him in this seat's reply after its filing of 22:22: "does each output of a modulator have a
 record of its own, kept when the output is drawn and not while it is only held?" His words were sent to the
 builder unchanged at 22:28 (MSG_sib_112); the record of the ruling is the builder's to keep, and this file
 does not stand in for it. This seat's stated next step on a yes: to type what "no record is shared by two
 outputs" rests on.
 Used as lemmas: this seat's row 391 (statements 2, 4, 6 and 12); the builder's row 385, statement 6; the
 pull-back seat's partyScore_book of November (K1's ruled score of any book, a joint record counted like a
 shared one, is the atom table of its listing) and atomTable_symm.
 ON FILE BEFORE THIS, found by the looks: partyScore_book and atomTable_symm, as above (row 391's statement 1
 is atomTable_symm; this seat's page of 22:21 did not name it); the pull-back seat's joint pair and this
 seat's source with a joint record of 2026-11-26, whose ruled score is two on the diagonal and one off it
 (row 391's control, statement 10, is of that kind); the builder's link charge of 2026-11-28, whose status
 line says "which families hold their members jointly ... is the world's to say".
status: PROVED, of any records and listing. Named hypotheses: that every record costs one amount above nought
 (B06's sentence is of this form; it is not consumed in a declared form here); that each output is party to a
 record of its own (the reading the author's yes is put on, as this seat reads it). Nothing is derived from the
 six inputs. That an output is party to no other record is NOT shown; it is what statements 2 to 6 are said
 about.
statement: in words.
 1. On a modulator's two outputs, with no cost below nought, the knock keeps K1's table with the sign of the
    output it turns over exactly when no record that costs anything has both outputs as parties and the two
    outputs score alike with themselves. This is the use the builder's row 386 makes of call 11, said of K1's
    table. Call 13 needs no hypothesis for K1's table: it is the same in either order by its form.
 2. On four outputs, with every record at one cost above nought and each output party to a record of its own,
    K1's table meets the hinge's four conditions at that cost exactly when each output is party to no record
    but its own.
 3. The same of K1's ruled score of any book, a joint record counted like a shared one: it meets the four
    conditions at that cost exactly when the book lists each output against its own record and no other.
 4. With every record at one cost above nought, K1's table meets the four conditions at some amount exactly
    when no record has two different outputs as parties and every output is party to equally many records.
 5. The one statement. Where K1's table at one cost meets the four conditions at some amount, the count read
    through it on two ways' numbers is that cost times the number of records an output is party to, times
    their overlap.
 6. Control. Each output with its own record and one more that no other output is party to, all at one cost.
    No record has two outputs, and the four conditions hold at twice the cost and not at the cost.
note: What it shows. With the author's yes read as "each output is party to a record of its own", and B06's one
 cost, the conditions that records 110 and 111 put on K1's table, at the scale of that one cost, are one
 sentence: an output is party to no record but its own. By ruling B and the ruling of 2026-11-28 18:41 that
 sentence says no output is a member of a family that pays for a link's record. Statement 1 says which part of
 it call 11's use is. Statements 5 and 6 answer the builder's MSG 072 of 22:34: the conditions give the count
 as the one cost times a whole number times the overlap, and the control shows that number need not be one.
 Nothing here says the sentence holds. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_K1s_ruled_table_of_four_outputs_each_with_one_record_of_its_own_at_one_cost_is_nought_across_headings_with_one_number_so_the_hinges_two_assumed_conditions_hold_of_own_records
import Theorems.Thm_APFPaper5_K3_the_score_is_kept_by_the_knock_exactly_when_the_table_is_so_premise_hS_is_the_ruling_on_holds_and_on_two_outputs_a_hold_must_carry_the_sign_of_what_it_turns_over
import Theorems.Thm_APFPaper5_K1_party_score

set_option autoImplicit false

namespace APFSib.NoOtherRecord

open APFPaper5.K1 APFSib.Score APFSib.K1sTableOfOwnRecords

/-- **1. On a modulator's two outputs the knock keeps K1's table with signs exactly when no costly record is
shared by the two and they score alike.** -/
theorem on_a_modulators_two_outputs_the_knock_keeps_K1s_table_with_signs_exactly_when_no_costly_record_is_shared_and_the_two_score_alike
    {W : Type*} [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (mark : Bool → W → Bool) :
    (∀ a b : Bool, atomTable w mark (Equiv.swap true false a) (Equiv.swap true false b) *
        (if a then -1 else 1) * (if b then -1 else 1) = atomTable w mark a b) ↔
      (∀ r, 0 < w r → mark true r = true → mark false r = true → False) ∧
        atomTable w mark true true = atomTable w mark false false := by
  rw [APFPaper5.K3.TheKnockKeepsTheScore.with_the_sign_of_what_it_turns_over_the_knock_keeps_a_table_on_two_outputs_exactly_when_the_diagonal_agrees_and_the_rest_is_opposite,
    ← an_entry_of_K1s_table_is_nought_exactly_when_no_costly_record_has_both_as_parties w hw mark true false]
  have hs := K1s_table_is_the_same_in_either_order w mark true false
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h1, by linarith⟩

/-- **2. With every record at one cost above nought and each output party to a record of its own, K1's table
meets the four conditions at that cost exactly when each output is party to no record but its own.** -/
theorem at_one_cost_with_a_record_of_its_own_for_each_output_K1s_table_meets_the_four_conditions_exactly_when_each_output_is_party_to_no_other_record
    {W : Type*} [Fintype W] [DecidableEq W] (w : W → ℝ) (eps : ℝ) (heps : 0 < eps) (hw : ∀ a, w a = eps)
    (mark : Fin 4 → W → Bool) (own : Fin 4 → W) (hinj : Function.Injective own)
    (hown : ∀ i, mark i (own i) = true) :
    (Symm4 (atomTable w mark) ∧ KeptByTheQuarterTurn4 (atomTable w mark) ∧ ApartAsK1_4 (atomTable w mark) ∧
        UnitsAsK1_4 (atomTable w mark) eps) ↔
      ∀ i a, mark i a = true → a = own i := by
  constructor
  · intro h i a ha
    have hd := ((K1s_table_meets_the_four_conditions_of_the_hinge_exactly_when_no_costly_record_is_shared_and_each_output_scores_the_one_amount
      w (fun a => by rw [hw a]; exact heps.le) mark eps).mp h).2 i
    rw [with_every_record_at_one_cost_two_outputs_score_that_cost_times_the_number_of_records_both_are_party_to
      w eps hw mark i i] at hd
    have hc : ((Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true)).card : ℝ) = 1 := by
      have h1 : eps * ((Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true)).card : ℝ) = eps * 1 := by
        rw [hd, mul_one]
      exact mul_left_cancel₀ heps.ne' h1
    have hc' : (Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true)).card = 1 := by
      exact_mod_cast hc
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc'
    have m1 : own i ∈ Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true) := by
      simp [hown i]
    have m2 : a ∈ Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true) := by
      simp [ha]
    rw [hx, Finset.mem_singleton] at m1 m2
    rw [m2, m1]
  · intro h
    exact K1s_table_of_four_own_records_at_one_cost_meets_the_four_conditions_of_the_hinge w mark own hinj
      (fun i a => ⟨h i a, fun e => by rw [e]; exact hown i⟩) eps (fun i => hw (own i))

/-- **3. The same of K1's ruled score of any book, a joint record counted like a shared one.** -/
theorem K1s_ruled_score_of_a_book_meets_the_four_conditions_exactly_when_it_lists_each_output_against_its_own_record_and_no_other
    {W : Type*} [Fintype W] [DecidableEq W] (w : W → ℝ) (eps : ℝ) (heps : 0 < eps) (hw : ∀ a, w a = eps)
    (mark : Fin 4 → W → Bool) (joint : W → Bool) (own : Fin 4 → W) (hinj : Function.Injective own)
    (hown : ∀ i, mark i (own i) = true) :
    (Symm4 (partyScore w (keepsB mark joint)) ∧ KeptByTheQuarterTurn4 (partyScore w (keepsB mark joint)) ∧
        ApartAsK1_4 (partyScore w (keepsB mark joint)) ∧ UnitsAsK1_4 (partyScore w (keepsB mark joint)) eps) ↔
      ∀ i a, mark i a = true → a = own i := by
  rw [partyScore_book]
  exact at_one_cost_with_a_record_of_its_own_for_each_output_K1s_table_meets_the_four_conditions_exactly_when_each_output_is_party_to_no_other_record
    w eps heps hw mark own hinj hown

/-- **4. With every record at one cost above nought, K1's table meets the four conditions at some amount
exactly when no record has two different outputs as parties and every output is party to equally many
records.** -/
theorem at_one_cost_K1s_table_meets_the_four_conditions_at_some_amount_exactly_when_no_record_has_two_outputs_and_all_outputs_have_equally_many_records
    {W : Type*} [Fintype W] (w : W → ℝ) (eps : ℝ) (heps : 0 < eps) (hw : ∀ a, w a = eps)
    (mark : Fin 4 → W → Bool) :
    (∃ c : ℝ, Symm4 (atomTable w mark) ∧ KeptByTheQuarterTurn4 (atomTable w mark) ∧
        ApartAsK1_4 (atomTable w mark) ∧ UnitsAsK1_4 (atomTable w mark) c) ↔
      (∀ a, ∀ i j : Fin 4, i ≠ j → mark i a = true → mark j a = true → False) ∧
        ∀ i j : Fin 4, (Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true)).card =
          (Finset.univ.filter (fun a => mark j a = true ∧ mark j a = true)).card := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => by rw [hw a]; exact heps.le
  have hd : ∀ i : Fin 4, atomTable w mark i i =
      eps * ((Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true)).card : ℝ) := fun i =>
    with_every_record_at_one_cost_two_outputs_score_that_cost_times_the_number_of_records_both_are_party_to
      w eps hw mark i i
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨hno, hc⟩ :=
      (K1s_table_meets_the_four_conditions_of_the_hinge_exactly_when_no_costly_record_is_shared_and_each_output_scores_the_one_amount
        w hw0 mark c).mp h
    refine ⟨fun a i j hij mi mj => hno a (by rw [hw a]; exact heps) i j hij mi mj, fun i j => ?_⟩
    have e : eps * ((Finset.univ.filter (fun a => mark i a = true ∧ mark i a = true)).card : ℝ) =
        eps * ((Finset.univ.filter (fun a => mark j a = true ∧ mark j a = true)).card : ℝ) := by
      rw [← hd i, ← hd j, hc i, hc j]
    exact_mod_cast mul_left_cancel₀ heps.ne' e
  · rintro ⟨hno, hcard⟩
    refine ⟨atomTable w mark 0 0,
      (K1s_table_meets_the_four_conditions_of_the_hinge_exactly_when_no_costly_record_is_shared_and_each_output_scores_the_one_amount
        w hw0 mark _).mpr ⟨fun a _ i j hij mi mj => hno a i j hij mi mj, fun i => ?_⟩⟩
    rw [hd i, hd 0, hcard i 0]

/-- **5. The one statement: where K1's table at one cost meets the four conditions, the count read through it is
that cost times the number of an output's records, times the overlap.** -/
theorem so_the_count_read_through_K1s_table_is_the_one_cost_times_the_number_of_an_outputs_records_times_the_overlap
    {W : Type*} [Fintype W] (w : W → ℝ) (eps : ℝ) (hw : ∀ a, w a = eps) (mark : Fin 4 → W → Bool) (c : ℝ)
    (h : Symm4 (atomTable w mark) ∧ KeptByTheQuarterTurn4 (atomTable w mark) ∧ ApartAsK1_4 (atomTable w mark) ∧
      UnitsAsK1_4 (atomTable w mark) c) (u v : APFSib.UnitWays.UWay) :
    form4 (atomTable w mark) (APFSib.UnitWays.numU u) (APFSib.UnitWays.numU v) =
      eps * ((Finset.univ.filter (fun a => mark 0 a = true ∧ mark 0 a = true)).card : ℝ) *
        (APFSib.UnitWays.overlapU u v : ℝ) := by
  obtain ⟨hS, hJ, hA, hU⟩ := h
  have h0 := hU.1
  simp [form4_explicit] at h0
  have hc : c = eps * ((Finset.univ.filter (fun a => mark 0 a = true ∧ mark 0 a = true)).card : ℝ) := by
    rw [← h0,
      with_every_record_at_one_cost_two_outputs_score_that_cost_times_the_number_of_records_both_are_party_to
        w eps hw mark 0 0]
  rw [a_score_that_extends_k1_over_a_ways_number_is_forced _ c hS hJ hA hU, hc]
  have hov : (((APFSib.UnitWays.numU u).r * (APFSib.UnitWays.numU v).r +
      (APFSib.UnitWays.numU u).x * (APFSib.UnitWays.numU v).x +
      (APFSib.UnitWays.numU u).y * (APFSib.UnitWays.numU v).y +
      (APFSib.UnitWays.numU u).z * (APFSib.UnitWays.numU v).z : ℤ) : ℝ) =
      (APFSib.UnitWays.overlapU u v : ℝ) := by
    congr 1
    revert u v
    decide
  rw [← hov]
  push_cast
  ring

/-- **6. Control: each output with its own record and one more that no other output is party to. The four
conditions hold at twice the cost and not at the cost.** -/
theorem control_each_output_with_its_own_record_and_one_more_that_no_other_output_shares_meets_the_four_conditions_at_twice_the_cost :
    ∃ (w : Fin 8 → ℝ) (mark : Fin 4 → Fin 8 → Bool), (∀ a, w a = 1) ∧
      (∀ i : Fin 4, ∃ a, mark i a = true ∧ ∀ j, mark j a = true → j = i) ∧
      (∀ (a : Fin 8) (i j : Fin 4), i ≠ j → mark i a = true → mark j a = true → False) ∧
      (Symm4 (atomTable w mark) ∧ KeptByTheQuarterTurn4 (atomTable w mark) ∧ ApartAsK1_4 (atomTable w mark) ∧
        UnitsAsK1_4 (atomTable w mark) 2) ∧
      ¬ UnitsAsK1_4 (atomTable w mark) 1 := by
  have hown : ∀ i : Fin 4, ∃ a : Fin 8, decide (a.val = i.val ∨ a.val = i.val + 4) = true ∧
      ∀ j : Fin 4, decide (a.val = j.val ∨ a.val = j.val + 4) = true → j = i := by decide
  have hno : ∀ (a : Fin 8) (i j : Fin 4), i ≠ j → decide (a.val = i.val ∨ a.val = i.val + 4) = true →
      decide (a.val = j.val ∨ a.val = j.val + 4) = true → False := by decide
  have hcount : ∀ i j : Fin 4, (Finset.univ.filter (fun a : Fin 8 =>
      decide (a.val = i.val ∨ a.val = i.val + 4) = true ∧
      decide (a.val = j.val ∨ a.val = j.val + 4) = true)).card = if i = j then 2 else 0 := by decide
  have key : ∀ i j : Fin 4, atomTable (fun _ : Fin 8 => (1 : ℝ))
      (fun (i : Fin 4) (a : Fin 8) => decide (a.val = i.val ∨ a.val = i.val + 4)) i j =
      if i = j then 2 else 0 := by
    intro i j
    rw [with_every_record_at_one_cost_two_outputs_score_that_cost_times_the_number_of_records_both_are_party_to
      _ 1 (fun _ => rfl), hcount, one_mul]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  refine ⟨fun _ => 1, fun (i : Fin 4) (a : Fin 8) => decide (a.val = i.val ∨ a.val = i.val + 4), fun _ => rfl,
    hown, hno,
    a_table_that_is_one_amount_on_the_diagonal_and_nought_off_it_meets_the_four_conditions_of_the_hinge _ 2 key,
    ?_⟩
  rintro ⟨h0, -⟩
  rw [form4_explicit] at h0
  simp only [key] at h0
  norm_num at h0

end APFSib.NoOtherRecord
