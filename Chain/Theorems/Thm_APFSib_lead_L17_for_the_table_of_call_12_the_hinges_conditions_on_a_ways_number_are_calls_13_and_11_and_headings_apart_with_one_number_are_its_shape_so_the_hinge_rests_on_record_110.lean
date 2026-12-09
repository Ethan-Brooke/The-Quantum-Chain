/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_lead_L17_for_the_table_of_call_12_the_hinges_conditions_on_a_ways_number_are_calls_13_and_11_and_headings_apart_with_one_number_are_its_shape_so_the_hinge_rests_on_record_110
title: Lead L17. For the table of call 12, the hinge's conditions on a way's number are calls 13 and 11, and
 headings apart with one number are its shape; so the hinge rests on record 110
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 21:44 Pacific: "Proceed", to this seat's next step
 of 19:49 (the last two of the five things, where the hinge of 2026-11-27 only assumed them). A direction; not
 a ruling. The builder's MSG 067 of 21:53, point 4, opens lead L17 (whether the rulings give the hinge's four
 conditions on its own carrier) and gives this seat the first call on who types it; a message of another seat
 is information, not an instruction. Rulings set beside it, by the builder's record 110 of 21:50 (the author,
 21:45: "I agree with the rulings", "Proceed as advised"): call 11, a hold keeps K1's table with the sign of
 each distinction it turns over; call 12, a count at a place reads each way through K1's table on its two
 outputs, each output as a sign, (a) the sign, (b) nought across headings, (c) one table for both headings;
 call 13, K1's table on two outputs is the same in either order. The forms of calls 11 and 13 are the
 builder's hypotheses hor and hsym of his rows 385 and 386, copied here. Used as a lemma: this seat's hinge of
 2026-11-27, statement 2, with its definitions.
status: PROVED, of any real table on a place's two outputs and of this seat's SUPPLIED unit ways and numbers.
 Named hypotheses, where used: hsym (call 13) and hor (call 11), in the builder's forms. Nothing is derived
 from the six inputs. That record 110 is the author's ruling is the builder's record; this file takes no call
 as ruled by itself.
statement: in words. The table of call 12 on a way's number: the table on the two outputs set on each heading,
 and nought between the headings.
 1. Its form on two unit ways' numbers is call 12's count: on one heading, each way's two outputs as signs with
    the table between them; across headings, nought.
 2. It is the same in either order, in the hinge's sense, exactly when the table on the two outputs is: call 13.
 3. The common quarter turn keeps it, in the hinge's sense, exactly when the knock keeps the table on the two
    outputs with the sign of the output it turns over: call 11.
 4. It is nought between the headings, and scores the unit of each heading the table's value at the first
    output with itself: call 12 (b) and (c) are its shape.
 5. So under calls 13 and 11 it meets all four of the hinge's conditions, and by the hinge its form on any two
    numbers is that value times the sum of the products of their four parts; on a number with itself, that
    value times the weight.
note: What it shows. The hinge's four named conditions of 2026-11-27, said of the table that call 12 reads a
 count through, are record 110's calls: two of them exactly (statements 2 and 3), two by the table's shape
 (statement 4). So the hinge's conclusion stands on record 110 for that table, on any way's number and not
 only on unit ways. Nothing here derives a call. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Theorems.Thm_APFSib_K1s_score_carried_over_a_ways_number_is_forced_to_be_the_weight_and_adds_over_a_tests_outcomes_while_on_a_joint_K1_adds_where_the_weight_multiplies
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs

set_option autoImplicit false

namespace APFSib.TheHingeOnRecord110

open APFPaper6.TurnRule3 APFSib.Links APFSib.Score APFSib.UnitWays APFMark.Inside

/-- **1. Its form on two unit ways' numbers is call 12's count.** -/
theorem the_form_of_the_table_of_call_12_on_two_unit_ways_numbers_is_the_count_of_call_12
    (G : Bool → Bool → ℝ) (u v : UWay) :
    form4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] (numU u) (numU v) =
      if u.1 = v.1 then
        ∑ i : Bool, ∑ j : Bool,
          (signZ (if i then u.2.1 else u.2.2) : ℝ) * G i j * (signZ (if j then v.2.1 else v.2.2) : ℝ)
      else 0 := by
  obtain ⟨h, a, b⟩ := u
  obtain ⟨h', a', b'⟩ := v
  simp only [form4_explicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  cases h <;> cases h' <;> simp [numU] <;> ring

/-- **2. It is the same in either order exactly when the table on the two outputs is: call 13.** -/
theorem it_is_the_same_in_either_order_exactly_when_the_table_on_the_two_outputs_is (G : Bool → Bool → ℝ) :
    Symm4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] ↔ ∀ a b, G a b = G b a := by
  constructor
  · intro h a b
    have h01 : G true false = G false true := h 0 1
    cases a <;> cases b <;> first | rfl | exact h01 | exact h01.symm
  · intro h i j
    have h1 : G true false = G false true := h true false
    fin_cases i <;> fin_cases j <;> first | rfl | exact h1 | exact h1.symm

/-- **3. The common quarter turn keeps it exactly when the knock keeps the table on the two outputs with the
sign of the output it turns over: call 11.** -/
theorem the_common_quarter_turn_keeps_it_exactly_when_the_knock_keeps_the_table_with_signs
    (G : Bool → Bool → ℝ) :
    KeptByTheQuarterTurn4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] ↔
      ∀ a b : Bool, G (Equiv.swap true false a) (Equiv.swap true false b) * (if a then -1 else 1) *
        (if b then -1 else 1) = G a b := by
  constructor
  · intro hJ
    have j00 := hJ ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩
    have j01 := hJ ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩
    simp only [form4_explicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, iTurn_apply] at j00 j01
    norm_num at j00 j01
    intro a b
    cases a <;> cases b <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith
  · intro hor q q'
    have e1 := hor true true
    have e2 := hor true false
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, if_true, Bool.false_eq_true, if_false] at e1 e2
    have hff : G false false = G true true := by linarith
    have hft : G false true = -G true false := by linarith
    simp only [form4_explicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, iTurn_apply, hff, hft]
    push_cast
    ring

/-- **4. It is nought between the headings, and scores the unit of each heading the table's value at the first
output with itself: call 12 (b) and (c) are its shape.** -/
theorem it_is_nought_between_the_headings_and_scores_the_unit_of_each_heading_alike (G : Bool → Bool → ℝ) :
    ApartAsK1_4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] ∧
      UnitsAsK1_4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] (G true true) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q q' ⟨hy, hz⟩ ⟨hr, hx⟩
    simp only [form4_explicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hy, hz, hr, hx]
    push_cast
    ring
  · simp only [form4_explicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  · simp only [form4_explicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- **5. So under calls 13 and 11 it meets all four of the hinge's conditions, and its form is the hinge's.** -/
theorem so_under_calls_13_and_11_the_table_of_call_12_meets_the_hinge_and_its_form_is_the_hinges
    (G : Bool → Bool → ℝ) (hsym : ∀ a b, G a b = G b a)
    (hor : ∀ a b : Bool, G (Equiv.swap true false a) (Equiv.swap true false b) * (if a then -1 else 1) *
        (if b then -1 else 1) = G a b) :
    (Symm4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] ∧
      KeptByTheQuarterTurn4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] ∧
      ApartAsK1_4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] ∧
      UnitsAsK1_4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] (G true true)) ∧
      (∀ q q' : Num4, form4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] q q' =
        G true true * ((q.r : ℝ) * q'.r + (q.x : ℝ) * q'.x + (q.y : ℝ) * q'.y + (q.z : ℝ) * q'.z)) ∧
      ∀ q : Num4, form4 ![![G true true, G true false, 0, 0], ![G false true, G false false, 0, 0],
        ![0, 0, G true true, G true false], ![0, 0, G false true, G false false]] q q = G true true * (weight q : ℝ) := by
  have hS := (it_is_the_same_in_either_order_exactly_when_the_table_on_the_two_outputs_is G).mpr hsym
  have hJ := (the_common_quarter_turn_keeps_it_exactly_when_the_knock_keeps_the_table_with_signs G).mpr hor
  obtain ⟨hA, hU⟩ := it_is_nought_between_the_headings_and_scores_the_unit_of_each_heading_alike G
  exact ⟨⟨hS, hJ, hA, hU⟩, a_score_that_extends_k1_over_a_ways_number_is_forced _ _ hS hJ hA hU,
    on_a_number_with_itself_the_forced_score_is_eps_times_the_weight _ _ hS hJ hA hU⟩

end APFSib.TheHingeOnRecord110
