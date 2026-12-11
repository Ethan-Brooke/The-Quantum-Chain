/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K2_the_knock_rearranges_a_places_two_outputs_by_a_permutation_with_one_turned_over_keeps_the_table_that_treats_them_alike_and_comes_back_in_four_so_it_is_a_hold
title: The knock rearranges a place's two outputs by a permutation with one turned over, keeps the table that
 treats them alike, and comes back in four; so it is a hold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 17:34 Pacific: "Tee up the calls and let's
 continue the derivations". A direction; not a ruling. The call it bears on is call 1 of this seat's tee-up of
 17:37 today: a place's own distinctions are its two outputs. Rulings used, by the records on file: 16 November 16:41 HST,
 a hold rearranges the listed distinctions by a permutation, each on one side or the other, and K1's table is
 kept (typed as IsHold, Def_APFPaper5_K2_Hold); 16 November 19:24 HST, a hold has an admitted reverse; 20
 November 17:50 HST, a turn in place is a hold when it rearranges the context's own distinctions. This seat's
 theorems of 25 November: Spencer-Brown's modulator steps its two outputs by the quarter turn. Imported: the
 typed hold, and row 375 (pass 374).
status: PROVED. The listed distinctions are a place's two outputs, read as they are; the knock is the map
 (a, b) to (not b, a) of the two outputs, as the modulator's step and Sib's knockU have it. That the place's
 own distinctions are its two outputs is this seat's reading. K1's table on two outputs is a parameter G;
 statement 3 takes the overlap's table, one for an output with itself and nought for two different outputs.
statement: in words.
 1. (the_knock_rearranges_the_two_outputs_by_a_permutation_with_one_turned_over) After a knock the first output
    reads the second turned over, and the second reads the first.
 2. (the_knock_keeps_a_table_exactly_when_the_table_treats_the_two_outputs_alike) It keeps a table on the two
    outputs exactly when the table gives each output with itself one value, and the two in either order one.
 3. (so_against_the_overlaps_table_the_knock_is_a_hold) So against the overlap's table, one for an output with
    itself and nought for two, the knock is a hold, as typed.
 4. (the_knock_comes_back_in_four_and_three_knocks_are_its_way_back) Four knocks come back; three knocks undo
    one: the admitted reverse.
 5. (control_against_a_table_that_tells_the_two_outputs_apart_the_knock_is_no_hold) Control: against a table
    giving the first output with itself a value other than the second's, the knock is no hold under any
    turning over.
note: What it shows. Call 1, that the common knock is a turn in place, comes down to one identification: a
 place's own distinctions are its two outputs. Given that, the knock rearranges them by a permutation, keeps
 K1's table where the table treats the two alike, as the overlap does, and has a way back. By 16 November
 16:41 and 19:24 it is a hold; by 20 November 17:50 it is a turn in place. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_Hold
import Theorems.Thm_APFOne_a_family_of_contexts_at_a_point_holds_a_tally_its_number_the_sum_of_its_members_its_order_unread_and_by_B01_with_counts_one_and_two_ways_at_a_time_the_family_is_its_tally

set_option autoImplicit false

namespace APFPaper5.K2.TheKnockIsAHold

/-- **1. After a knock the first output reads the second turned over, and the second reads the first.** -/
theorem the_knock_rearranges_the_two_outputs_by_a_permutation_with_one_turned_over :
    RearrangesFamily (fun (i : Bool) (x : Bool × Bool) => if i then x.1 else x.2) id
      (fun x : Bool × Bool => (!x.2, x.1)) (Equiv.swap true false : Bool → Bool) (fun i => i) := by
  intro i x
  cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- **2. The knock keeps a table exactly when the table treats the two outputs alike.** -/
theorem the_knock_keeps_a_table_exactly_when_the_table_treats_the_two_outputs_alike (G : Bool → Bool → ℝ) :
    KeepsTable G (Equiv.swap true false : Bool → Bool) ↔ G true true = G false false ∧ G true false = G false true := by
  constructor
  · intro h
    have e1 := h true true
    have e2 := h true false
    rw [Equiv.swap_apply_left] at e1 e2
    rw [Equiv.swap_apply_right] at e2
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨h1, h2⟩ a b
    cases a <;> cases b <;> simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith

/-- **3. Against the overlap's table the knock is a hold.** -/
theorem so_against_the_overlaps_table_the_knock_is_a_hold :
    IsHold (fun (i : Bool) (x : Bool × Bool) => if i then x.1 else x.2) id
      (fun i j : Bool => if i = j then (1 : ℝ) else 0) (fun x : Bool × Bool => (!x.2, x.1))
      (Equiv.swap true false) (fun i => i) :=
  ⟨the_knock_rearranges_the_two_outputs_by_a_permutation_with_one_turned_over,
    (the_knock_keeps_a_table_exactly_when_the_table_treats_the_two_outputs_alike _).2 ⟨by simp, by simp⟩⟩

/-- **4. Four knocks come back; three knocks undo one.** -/
theorem the_knock_comes_back_in_four_and_three_knocks_are_its_way_back :
    (∀ x : Bool × Bool, (fun x : Bool × Bool => (!x.2, x.1))^[4] x = x) ∧
      ∀ x : Bool × Bool, (fun x : Bool × Bool => (!x.2, x.1))^[3] ((fun x : Bool × Bool => (!x.2, x.1)) x) = x := by
  constructor <;> intro x <;> obtain ⟨a, b⟩ := x <;> cases a <;> cases b <;> rfl

/-- **5. Control: against a table that tells the two outputs apart the knock is no hold.** -/
theorem control_against_a_table_that_tells_the_two_outputs_apart_the_knock_is_no_hold (G : Bool → Bool → ℝ)
    (hG : G true true ≠ G false false) (sigma : Equiv.Perm Bool) (flip : Bool → Bool)
    (h : IsHold (fun (i : Bool) (x : Bool × Bool) => if i then x.1 else x.2) id G
      (fun x : Bool × Bool => (!x.2, x.1)) sigma flip) : False := by
  obtain ⟨hr, hk⟩ := h
  have s1 : sigma true = false := by
    by_contra hs
    have hst : sigma true = true := by cases e : sigma true <;> simp_all
    have e1 := hr true (false, false)
    have e2 := hr true (false, true)
    simp [hst] at e1 e2
    simp_all
  have e := hk true true
  rw [s1] at e
  exact hG e.symm

end APFPaper5.K2.TheKnockIsAHold
