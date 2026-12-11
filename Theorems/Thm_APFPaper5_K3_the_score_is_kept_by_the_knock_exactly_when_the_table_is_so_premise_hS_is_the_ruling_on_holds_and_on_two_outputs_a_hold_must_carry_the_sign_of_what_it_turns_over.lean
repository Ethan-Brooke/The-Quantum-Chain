/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_the_score_is_kept_by_the_knock_exactly_when_the_table_is_so_premise_hS_is_the_ruling_on_holds_and_on_two_outputs_a_hold_must_carry_the_sign_of_what_it_turns_over
title: The score is kept by the knock exactly when the table is; so premise hS is the ruling on holds; and on two
 outputs a hold must carry the sign of what it turns over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 18:37 Pacific: "Proceed", to lead L9 of BASIS version
 1: discharge premise hS (the common knock keeps the score) from rulings already ruled. A direction; not a ruling.
 Rulings used, by the records on file: 16 November 16:41 HST, a hold rearranges the listed distinctions by a
 permutation, each on one side or the other, and K1's table is kept (typed as IsHold); 20 November 17:50 HST, a
 turn in place is a hold; record 109, call 1, a place's own distinctions are its two outputs. Rows 367 and 376.
status: PROVED, of Sib's SUPPLIED tallies and the typed hold. No hypothesis on the world is added.
statement: in words.
 1. (knocking_a_tally_then_reading_it_at_a_knocked_way_reads_the_way) A tally knocked, read at a knocked way, reads
    what the tally read at the way.
 2. (where_the_knock_keeps_the_table_it_keeps_the_score) Where the knock keeps the table, it keeps the score
    summed over every two tallies.
 3. (so_the_score_is_kept_exactly_when_the_table_is) With row 367, statement 3: the score is kept exactly when the
    table is.
 4. (the_knock_is_a_hold_of_a_places_unit_ways_against_a_table_exactly_when_it_keeps_the_table) With a place's
    unit ways as the listed distinctions, the knock is a hold as typed, against a table, exactly when it keeps the
    table. So premise hS is the typed form of 17:50 said of the knock.
 5. (control_on_two_outputs_the_typed_hold_keeps_a_table_whose_count_on_ways_the_knock_does_not_keep) Control. On
    a place's two outputs, the typed hold keeps the table of all ones, as row 376 statement 2 allows, yet the
    count it gives on ways is four for a way with itself and nought for the knocked way with itself.
 6. (with_the_sign_of_what_it_turns_over_the_knock_keeps_a_table_on_two_outputs_exactly_when_the_diagonal_agrees_and_the_rest_is_opposite)
    Where keeping a table carries the sign of a distinction turned over, the knock keeps a table on the two
    outputs exactly when its two diagonal entries agree and its two other entries are opposite.
 7. (so_a_table_the_same_in_either_order_that_the_knock_keeps_with_signs_is_a_multiple_of_the_overlaps) So a
    table the same in either order that the knock keeps, with signs, is a multiple of the overlap's table.
note: What it shows. Premise hS is no premise of its own. It is the table kept (statement 3), and that is the knock
 being a hold of a place's unit ways (statement 4), which 17:50 gives. A finding on the typed hold: it keeps a
 table without the sign of a distinction turned over. On a place's unit ways the knock turns nothing over, so
 nothing is lost. On the two outputs, as call 1 has them, the knock turns one over, and the typed keeping is too
 weak (statement 5). Carried with its sign, the keeping makes K1's table on two outputs, the same in either order,
 a multiple of the overlap's (statements 6 and 7). No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFPaper5_K2_the_knock_rearranges_a_places_two_outputs_by_a_permutation_with_one_turned_over_keeps_the_table_that_treats_them_alike_and_comes_back_in_four_so_it_is_a_hold
import Theorems.Thm_APFPaper5_K3_where_every_hold_keeps_the_score_the_common_knock_keeps_the_table_and_a_way_meeting_its_reverse_alone_does_not_give_that_the_reverse_turns_every_reading_over

set_option autoImplicit false

open APFSib.UnitWays APFPaper5.K2 APFPaper5.K3.TheThreeReadings

namespace APFPaper5.K3.TheKnockKeepsTheScore

/-- **1. A tally knocked, read at a knocked way, reads what the tally read at the way.** -/
theorem knocking_a_tally_then_reading_it_at_a_knocked_way_reads_the_way (n : Tally) (u : UWay) :
    knockT n (knockU u) = n u := by
  obtain ⟨a, b, c⟩ := u
  cases b <;> cases c <;> rfl

/-- **2. Where the knock keeps the table, it keeps the score.** -/
theorem where_the_knock_keeps_the_table_it_keeps_the_score (P : UWay → UWay → ℤ)
    (hk : ∀ w w', P (knockU w) (knockU w') = P w w') (n m : Tally) :
    ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v' := by
  let e : UWay ≃ UWay :=
    ⟨knockU, fun v => (v.1, v.2.2, !v.2.1), fun u => by obtain ⟨a, b, c⟩ := u; cases b <;> cases c <;> rfl,
      fun v => by obtain ⟨a, b, c⟩ := v; cases b <;> cases c <;> rfl⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun u' _ => ?_)
  show knockT n (knockU u) * P (knockU u) (knockU u') * knockT m (knockU u') = n u * P u u' * m u'
  rw [knocking_a_tally_then_reading_it_at_a_knocked_way_reads_the_way,
    knocking_a_tally_then_reading_it_at_a_knocked_way_reads_the_way, hk]

/-- **3. The score is kept exactly when the table is.** -/
theorem so_the_score_is_kept_exactly_when_the_table_is (P : UWay → UWay → ℤ) :
    (∀ n m : Tally, ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v') ↔
      ∀ w w', P (knockU w) (knockU w') = P w w' :=
  ⟨where_the_common_knock_keeps_the_score_it_keeps_the_table P, where_the_knock_keeps_the_table_it_keeps_the_score P⟩

/-- **4. With a place's unit ways listed, the knock is a hold against a table exactly when it keeps it.** -/
theorem the_knock_is_a_hold_of_a_places_unit_ways_against_a_table_exactly_when_it_keeps_the_table
    (P : UWay → UWay → ℤ) :
    IsHold (fun (i : UWay) (x : UWay) => decide (x = i)) id (fun a b => (P a b : ℝ)) knockU
        ⟨fun v => (v.1, v.2.2, !v.2.1), knockU,
          fun v => by obtain ⟨a, b, c⟩ := v; cases b <;> cases c <;> rfl,
          fun u => by obtain ⟨a, b, c⟩ := u; cases b <;> cases c <;> rfl⟩
        (fun _ => false) ↔
      ∀ w w', P (knockU w) (knockU w') = P w w' := by
  have back : ∀ u : UWay, ((knockU u).1, (knockU u).2.2, !(knockU u).2.1) = u := by
    intro u; obtain ⟨a, b, c⟩ := u; cases b <;> cases c <;> rfl
  have fwd : ∀ v : UWay, knockU (v.1, v.2.2, !v.2.1) = v := by
    intro v; obtain ⟨a, b, c⟩ := v; cases b <;> cases c <;> rfl
  constructor
  · rintro ⟨_, hkeep⟩ w w'
    have e := hkeep (knockU w) (knockU w')
    simp only [Equiv.coe_fn_mk, back] at e
    exact_mod_cast e.symm
  · intro hk
    refine ⟨fun i x => ?_, fun a b => ?_⟩
    · simp only [id, Equiv.coe_fn_mk, Bool.false_xor]
      by_cases h : x = (i.1, i.2.2, !i.2.1)
      · subst h; simp [fwd]
      · have h' : knockU x ≠ i := fun hx => h (by rw [← hx, back])
        simp [h, h']
    · simp only [Equiv.coe_fn_mk]
      have e := hk (a.1, a.2.2, !a.2.1) (b.1, b.2.2, !b.2.1)
      rw [fwd, fwd] at e
      exact_mod_cast e.symm

/-- **5. Control: on two outputs the typed hold keeps a table whose count on ways the knock does not keep.** -/
theorem control_on_two_outputs_the_typed_hold_keeps_a_table_whose_count_on_ways_the_knock_does_not_keep :
    KeepsTable (fun _ _ : Bool => (1 : ℝ)) (Equiv.swap true false : Bool → Bool) ∧
      (let PG : UWay → UWay → ℤ := fun w w' =>
        if w.1 = w'.1 then (APFMark.Inside.signZ w.2.1 + APFMark.Inside.signZ w.2.2) *
          (APFMark.Inside.signZ w'.2.1 + APFMark.Inside.signZ w'.2.2) else 0
       PG (true, false, false) (true, false, false) = 4 ∧
        PG (knockU (true, false, false)) (knockU (true, false, false)) = 0) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro PG
  refine ⟨?_, ?_⟩ <;> simp [PG, knockU, APFMark.Inside.signZ]

/-- **6. With the sign of what it turns over, the knock keeps a table on two outputs exactly when the diagonal
agrees and the rest is opposite.** -/
theorem with_the_sign_of_what_it_turns_over_the_knock_keeps_a_table_on_two_outputs_exactly_when_the_diagonal_agrees_and_the_rest_is_opposite
    (G : Bool → Bool → ℝ) :
    (∀ a b : Bool, G (Equiv.swap true false a) (Equiv.swap true false b) * (if a then -1 else 1) *
        (if b then -1 else 1) = G a b) ↔
      G true true = G false false ∧ G true false = -G false true := by
  constructor
  · intro h
    have e1 := h true true
    have e2 := h true false
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, if_true] at e1 e2
    simp only [Bool.false_eq_true, if_false] at e2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ a b
    cases a <;> cases b <;> simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Bool.false_eq_true,
      if_true, if_false] <;> linarith

/-- **7. A table the same in either order that the knock keeps with signs is a multiple of the overlap's.** -/
theorem so_a_table_the_same_in_either_order_that_the_knock_keeps_with_signs_is_a_multiple_of_the_overlaps
    (G : Bool → Bool → ℝ) (hsym : ∀ a b, G a b = G b a)
    (h : ∀ a b : Bool, G (Equiv.swap true false a) (Equiv.swap true false b) * (if a then -1 else 1) *
        (if b then -1 else 1) = G a b) :
    ∀ a b, G a b = G true true * (if a = b then 1 else 0) := by
  obtain ⟨h1, h2⟩ :=
    (with_the_sign_of_what_it_turns_over_the_knock_keeps_a_table_on_two_outputs_exactly_when_the_diagonal_agrees_and_the_rest_is_opposite
      G).1 h
  have h3 := hsym true false
  intro a b
  cases a <;> cases b <;> simp <;> linarith

end APFPaper5.K3.TheKnockKeepsTheScore
