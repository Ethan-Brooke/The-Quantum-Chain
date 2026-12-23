/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; research, record 196)
name: APFBuilder_the_two_zeros_on_the_B06_tariff_the_floor_keeps_no_record_the_ceiling_keeps_only_joint_records_both_draw_nothing_alone_and_a_homogenized_ceiling_tells_no_member_apart
title: The two zeros on B06's tariff: the floor keeps no record, the ceiling keeps only joint records; both draw
 no distinction alone, and a homogenized ceiling tells no member apart
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-21 13:14 Pacific ("Yes"), answering this seat's question of 13:12, whether
 to type the two zeros as the next row: the floor and the ceiling as different states that both have zero
 individually drawn distinctions. The two-zeros discipline is Paper 41's (v0.11, Technical Supplement S15, beside
 Theorem S15.1, the aeon turnover, banked as check_T_aeon_turnover at [P_structural_reading]): the ceiling zero is
 "content at the ledger maximum, homogenized by horizon equipartition, no distinction maintained"; the floor zero
 is "no content at all"; the two "are not state-identical" and are identified "only at the level that is actually
 shared: the maintained-distinction count (zero)". The author at 13:15 asked this seat to read Paper 41. Auditor 244: "draws
 no individual distinction" is weaker than "keeps no record"; row 330's control step 2 draws none and keeps the
 tie. Used: row 330's forms and its control, row 3745 (the score and the form) and row 3746 (the void rung).
status: RESEARCH. Theorems on row 330's forms, row 330's control and rows 3745 and 3746; no definitions.
statement: A step g keeps the records keeps g; the record of a distinction d is recOf d; the record r is of the
 distinctions of r; the bill is row 330's cost. Drawn alone means its own record is kept (row 330's Draws).
 1. The floor zero: a step that keeps no record bills nothing and draws no distinction.
 2. Under row 330's typing of sentence 6, a record of two or more distinctions is no distinction's own record.
 3. Where every kept record is of two or more distinctions, no distinction is drawn alone.
 4. The two zeros: a step that keeps no record and a step that keeps some records, each of two or more
    distinctions, both draw no distinction alone; the first bills nothing, the second bills more than nothing, and
    their kept sets differ.
 5. At the floor K1's score is nought for every pair.
 6. Homogenized: where every kept record is of every member, K1's score is epsilon times the number of kept records
    for every pair, and the form at x is that number times epsilon times the square of the sum of x.
 7. A homogenized step tells no member apart: with two members, K1's diagonal is not faithful there.
 8. Row 330's control has both zeros: step 0 keeps no record, step 2 keeps the tie's record alone; both draw neither
    member alone; with C equal to epsilon, the floor has room for one more record and the ceiling is saturated;
    and K1's diagonal at the ceiling is not faithful.
 9. Control: no member's own record kept, yet every member told apart. Three distinctions; the three records of
    pairs kept, no own record: nothing is drawn alone, and K1's diagonal is faithful.
note: Paper 41's two zeros share a count of maintained distinctions. On B06's tariff there are two candidate counts:
 distinctions drawn alone (their own record kept) and distinctions told apart (K1's diagonal faithful on them).
 Both zeros have no distinction drawn alone (4). That count does not make a ceiling homogenized: the control of 9
 draws nothing alone and still tells every member apart. A homogenized ceiling, every kept record of every member,
 tells no member apart (7), and so does the floor (5). Paper 41's "family size" F_t (horizon plus radiation rank,
 N_0 at the saturated start) is a count of what is kept; its "maintained-distinction count" is zero at the same
 row; here the two are the bill's count and the drawn-alone count, which come apart at the ceiling (4). Reading
 the horizon's equipartition as "every kept record is of every member" is this seat's reading, not derived. This
 file does not type the export or exit of Paper 41's trajectory, a horizon, an area, a patch or a turnover; it
 does not show that either zero is attained by an admissible protocol. No count change is claimed. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_the_occupant_from_the_void_to_saturation_on_the_B06_tariff_the_record_count_is_at_most_the_floor_of_C_over_epsilon_saturation_is_that_count_and_the_void_step_always_fits
import Theorems.Thm_APFB06_a_control_context_meets_the_proposed_forms_of_revision_2026_11_28_1_and_the_basements_last_sentence_with_its_crossing_carrying_the_knock_no_gate_and_carrying_three_four_a_gate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFBuilder.TwoZeros

open APFPaper5.K1 APFB06.FormsAtRevision1128 APFBuilder.OccupantFirstK1 APFBuilder.VoidToSaturation

/-- 1. **The floor zero.** A step that keeps no record bills nothing and draws no distinction. -/
theorem the_floor_bills_nothing_and_draws_nothing {D Rec G : Type*} (eps : ℚ) (recOf : D → Rec)
    (keeps : G → Finset Rec) (g : G) (h : keeps g = ∅) :
    cost eps keeps g = 0 ∧ ∀ d, ¬ Draws recOf keeps g d := by
  refine ⟨the_void_bills_nothing eps keeps g h, fun d hd => ?_⟩
  unfold Draws at hd
  rw [h] at hd
  exact Finset.notMem_empty _ hd

/-- 2. Under row 330's typing of sentence 6, a record of two or more distinctions is no distinction's own record. -/
theorem a_joint_record_is_no_ones_own {D Rec : Type*} (recOf : D → Rec) (of : Rec → Finset D)
    (hfam : EveryRecordIsOfAFamily recOf of) (r : Rec) (hr : 2 ≤ (of r).card) (d : D) : recOf d ≠ r := by
  intro h
  have h1 := hfam.1 d
  rw [h] at h1
  rw [h1, Finset.card_singleton] at hr
  omega

/-- 3. Where every kept record is of two or more distinctions, no distinction is drawn alone. -/
theorem where_every_kept_record_is_joint_nothing_is_drawn_alone {D Rec G : Type*} (recOf : D → Rec)
    (of : Rec → Finset D) (hfam : EveryRecordIsOfAFamily recOf of) (keeps : G → Finset Rec) (g : G)
    (hjoint : ∀ r ∈ keeps g, 2 ≤ (of r).card) (d : D) : ¬ Draws recOf keeps g d := by
  intro hd
  exact a_joint_record_is_no_ones_own recOf of hfam (recOf d) (hjoint _ hd) d rfl

/-- 4. **The two zeros.** A step that keeps no record and a step that keeps some records, each of two or more
distinctions, both draw no distinction alone; the first bills nothing, the second more than nothing, and their
kept sets differ. -/
theorem the_two_zeros {D Rec G : Type*} (eps : ℚ) (heps : PaysEpsilon eps) (recOf : D → Rec)
    (of : Rec → Finset D) (hfam : EveryRecordIsOfAFamily recOf of) (keeps : G → Finset Rec) (g₀ g₁ : G)
    (hfloor : keeps g₀ = ∅) (hne : (keeps g₁).Nonempty) (hjoint : ∀ r ∈ keeps g₁, 2 ≤ (of r).card) :
    (∀ d, ¬ Draws recOf keeps g₀ d) ∧ (∀ d, ¬ Draws recOf keeps g₁ d) ∧
      cost eps keeps g₀ = 0 ∧ 0 < cost eps keeps g₁ ∧ keeps g₀ ≠ keeps g₁ := by
  obtain ⟨hbill, hdraw⟩ := the_floor_bills_nothing_and_draws_nothing eps recOf keeps g₀ hfloor
  refine ⟨hdraw, where_every_kept_record_is_joint_nothing_is_drawn_alone recOf of hfam keeps g₁ hjoint,
    hbill, ?_, ?_⟩
  · unfold cost
    have hc : (0 : ℚ) < (keeps g₁).card := by exact_mod_cast hne.card_pos
    exact mul_pos heps hc
  · rw [hfloor]
    exact fun h => (Finset.nonempty_iff_ne_empty.1 hne) h.symm

/-- 5. At the floor K1's score is nought for every pair. -/
theorem at_the_floor_the_score_is_nought {D Rec G : Type*} [Fintype D] [DecidableEq D] [Fintype Rec]
    [DecidableEq Rec] (eps : ℚ) (keeps : G → Finset Rec) (g : G) (h : keeps g = ∅) (of : Rec → Finset D)
    (joint : Rec → Bool) (i j : D) :
    partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint) i j = 0 := by
  rw [the_score_counts_the_kept_records_both_are_of, h, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
    mul_zero]

/-- 6. **Homogenized.** Where every kept record is of every member, K1's score is epsilon times the number of
kept records for every pair. -/
theorem a_homogenized_step_scores_every_pair_alike {D Rec G : Type*} [Fintype D] [DecidableEq D] [Fintype Rec]
    [DecidableEq Rec] (eps : ℚ) (keeps : G → Finset Rec) (g : G) (of : Rec → Finset D)
    (hhom : ∀ r ∈ keeps g, of r = Finset.univ) (joint : Rec → Bool) (i j : D) :
    partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint) i j = (eps : ℝ) * (keeps g).card := by
  rw [the_score_counts_the_kept_records_both_are_of]
  rw [Finset.filter_true_of_mem]
  intro a ha
  rw [hhom a ha]
  exact ⟨Finset.mem_univ i, Finset.mem_univ j⟩

/-- 6. The homogenized form at x: epsilon times the number of kept records times the square of the sum of x. -/
theorem the_homogenized_form {D Rec G : Type*} [Fintype D] [DecidableEq D] [Fintype Rec] [DecidableEq Rec]
    (eps : ℚ) (keeps : G → Finset Rec) (g : G) (of : Rec → Finset D)
    (hhom : ∀ r ∈ keeps g, of r = Finset.univ) (joint : Rec → Bool) (x : D → ℝ) :
    tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint)) x x =
      (eps : ℝ) * (keeps g).card * (∑ i, x i) ^ 2 := by
  rw [partyScore_book, atomTable_form]
  have h : ∀ a : Rec, (if a ∈ keeps g then (eps : ℝ) else 0) * (∑ i, x i * ind (decide (i ∈ of a))) ^ 2 =
      if a ∈ keeps g then (eps : ℝ) * (∑ i, x i) ^ 2 else 0 := by
    intro a
    by_cases ha : a ∈ keeps g
    · rw [if_pos ha, if_pos ha, hhom a ha]
      simp [ind]
    · rw [if_neg ha, if_neg ha, zero_mul]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- 7. **A homogenized step tells no member apart.** With two members, K1's diagonal is not faithful there. -/
theorem a_homogenized_step_tells_no_member_apart {D Rec G : Type*} [Fintype D] [DecidableEq D] [Fintype Rec]
    [DecidableEq Rec] (eps : ℚ) (keeps : G → Finset Rec) (g : G) (of : Rec → Finset D)
    (hhom : ∀ r ∈ keeps g, of r = Finset.univ) (joint : Rec → Bool) (i j : D) (hij : i ≠ j) :
    ¬ FaithfulNonnegDiagonal (tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint))) (LinearEquiv.refl ℝ (D → ℝ)) := by
  intro hF
  have hsum : (∑ k, (Pi.single i (1 : ℝ) - Pi.single j 1 : D → ℝ) k) = 0 := by
    simp [Finset.sum_sub_distrib]
  have hx := hF.2 (Pi.single i (1 : ℝ) - Pi.single j 1) (by
    rw [LinearEquiv.refl_apply, the_homogenized_form eps keeps g of hhom joint, hsum]
    ring)
  have hi := congrFun hx i
  simp [hij] at hi

/-- 8. **Row 330's control has both zeros.** Step 0 keeps no record and step 2 keeps the tie's record alone; both
draw neither member alone. With C equal to epsilon the floor has room for one more record and the ceiling is
saturated; and K1's diagonal at the ceiling is not faithful. -/
theorem row_330s_control_has_both_zeros (eps : ℚ) (heps : PaysEpsilon eps) (joint : Fin 3 → Bool) :
    (∀ d, ¬ Draws Control.recOf Control.keeps 0 d) ∧ (∀ d, ¬ Draws Control.recOf Control.keeps 2 d) ∧
      cost eps Control.keeps 0 = 0 ∧ cost eps Control.keeps 2 = eps ∧
      (eps : ℝ) ≤ (eps : ℝ) - ((cost eps Control.keeps 0 : ℚ) : ℝ) ∧
      (eps : ℝ) - ((cost eps Control.keeps 2 : ℚ) : ℝ) < eps ∧
      ¬ FaithfulNonnegDiagonal (tableForm (partyScore (fun a => if a ∈ Control.keeps 2 then (eps : ℝ) else 0)
          (keepsB (fun d a => decide (d ∈ Control.of a)) joint))) (LinearEquiv.refl ℝ (Fin 2 → ℝ)) := by
  have hfam := Control.one_record_each_and_every_record_of_a_family.2
  have h0 : Control.keeps 0 = ∅ := by decide
  have h2 : Control.keeps 2 = {2} := by decide
  have hof : Control.of 2 = Finset.univ := by decide
  have hjoint : ∀ r ∈ Control.keeps 2, 2 ≤ (Control.of r).card := by
    intro r hr
    rw [h2, Finset.mem_singleton] at hr
    rw [hr, hof]
    decide
  obtain ⟨hd0, hd2, hb0, -, -⟩ := the_two_zeros eps heps Control.recOf Control.of hfam Control.keeps 0 2 h0
    (by rw [h2]; exact Finset.singleton_nonempty 2) hjoint
  have hb2 : cost eps Control.keeps 2 = eps := by
    unfold cost
    rw [h2, Finset.card_singleton, Nat.cast_one, mul_one]
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  refine ⟨hd0, hd2, hb0, hb2, ?_, ?_, ?_⟩
  · rw [hb0]
    push_cast
    linarith
  · rw [hb2]
    linarith
  · apply a_homogenized_step_tells_no_member_apart eps Control.keeps 2 Control.of _ joint 0 1 (by decide)
    intro r hr
    rw [h2, Finset.mem_singleton] at hr
    rw [hr, hof]

/-- 9. **Control: no member's own record kept, yet every member told apart.** Three distinctions, each with its
own record, and the three records of pairs; the step keeps the three pair records alone. Nothing is drawn alone,
and K1's diagonal is faithful. -/
theorem control_no_own_record_kept_yet_every_member_told_apart (eps : ℚ) (heps : PaysEpsilon eps)
    (joint : Fin 3 ⊕ Fin 3 → Bool) :
    EveryRecordIsOfAFamily (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
        (Sum.elim (fun d => ({d} : Finset (Fin 3))) (fun r => Finset.univ.erase r)) ∧
      (∀ r ∈ (Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)),
        2 ≤ ((Sum.elim (fun d => ({d} : Finset (Fin 3))) (fun r => Finset.univ.erase r)) r).card) ∧
      (∀ d, ¬ Draws (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
        (fun _ : Unit => Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) () d) ∧
      FaithfulNonnegDiagonal (tableForm (partyScore
          (fun a => if a ∈ Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) then (eps : ℝ) else 0)
          (keepsB (fun d a => decide (d ∈ (Sum.elim (fun d => ({d} : Finset (Fin 3)))
            (fun r => Finset.univ.erase r) a : Finset (Fin 3)))) joint)))
        (LinearEquiv.refl ℝ (Fin 3 → ℝ)) := by
  have hfam : EveryRecordIsOfAFamily (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
      (Sum.elim (fun d => ({d} : Finset (Fin 3))) (fun r => Finset.univ.erase r)) := by
    refine ⟨fun d => rfl, ?_⟩
    rintro (d | r)
    · exact Finset.singleton_nonempty d
    · revert r
      decide
  have hjoint : ∀ r ∈ (Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)),
      2 ≤ ((Sum.elim (fun d => ({d} : Finset (Fin 3))) (fun r => Finset.univ.erase r)) r).card := by
    decide
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  refine ⟨hfam, hjoint, where_every_kept_record_is_joint_nothing_is_drawn_alone _ _ hfam
    (fun _ : Unit => Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) () hjoint, ?_⟩
  rw [partyScore_book_faithful_iff _ (fun a => by split_ifs <;> [exact hpos.le; exact le_refl 0])]
  intro x hx
  have hw : ∀ r : Fin 3, (0 : ℝ) < if Sum.inr r ∈ Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)
      then (eps : ℝ) else 0 := by
    intro r
    rw [if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ r))]
    exact hpos
  have e0 := hx (Sum.inr 0) (hw 0)
  have e1 := hx (Sum.inr 1) (hw 1)
  have e2 := hx (Sum.inr 2) (hw 2)
  simp [Fin.sum_univ_three, ind] at e0 e1 e2
  funext k
  fin_cases k <;> simp <;> linarith

end APFBuilder.TwoZeros
