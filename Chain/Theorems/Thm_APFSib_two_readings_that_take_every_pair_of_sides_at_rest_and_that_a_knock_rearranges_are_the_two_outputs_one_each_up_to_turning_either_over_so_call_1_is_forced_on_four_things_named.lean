/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_two_readings_that_take_every_pair_of_sides_at_rest_and_that_a_knock_rearranges_are_the_two_outputs_one_each_up_to_turning_either_over_so_call_1_is_forced_on_four_things_named
title: Two readings that take every pair of sides at rest, and that a knock rearranges, are the two outputs,
 one each, up to turning either over. So call 1 is forced on four things named
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 10:07 Pacific: "finish call 1, i rule that a
 kept record is a mark that stays drawn - proceed with 12". "finish call 1" is a direction; the ruling in the
 same words was sent to the builder unchanged at 10:09 (MSG_sib_189), and its record is his to keep. What is
 finished: the one step this seat's page of 09:53 today left by hand under row 455, that the two readings
 are not one output twice. ON FILE: row 455 (this seat's file of 09:48 today, two seats), statements 15 and
 16. Imported: that file.
status: PROVED. No definition is added. Said of the archive's eightStep and settle. The four things are
 hypotheses here or are named in the note; nothing is derived from the six inputs.
statement: in words. Markers are numbered as the archive numbers them; the two outputs are markers 3 and 7.
 "At rest" is said of a settled state. The reading after a knock is the reading with the input crossed and
 four steps taken.
 1. Two readings that take every pair of sides at rest are not one reading twice, turned over or not.
 2. Take two readings, of any kind, that take every pair of sides at rest, each of which a knock leaves
    reading as one of the two before it, turned over or not. Then one of them reads at rest as marker 3,
    turned over or not, and the other as marker 7, turned over or not.
note: What it shows. Statement 2 is call 1, that a place's own distinctions are its two outputs, on four
 things named: (a) a place's own distinctions are two readings of its ring and input at rest; (b) B02's
 sentence on combinations of sides, read of states at rest; (c) the ruling of 16 November 16:41 HST, that a
 hold rearranges the distinctions by a permutation, each on one side or the other; (d) record 122, that a
 hold is the occupant's own step of re-entry, read as a run of knocks. Here (a) is the form of the
 statement, (b) is its first hypothesis, and (c) with (d) is its second and third. Turning either over, and
 which is called first, are the labelling of rows 420 and 421. NOT SHOWN. That a place's own distinctions
 are readings at rest, or that they are two. That B02's declared form is the hypothesis used here. That call
 1 and the ruling of 16:41 can both leave the count: each follows from the other under record 122 (the
 builder's row 454, statement 2, is the other direction). That any premise follows from FOUNDATION_INPUTS.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_which_marks_of_Spencer_Browns_ring_take_every_pair_of_sides_at_rest_the_two_outputs_or_the_input_up_to_turning_over_at_rest_is_settled_in_any_order_and_a_knocked_output_re_enters
import Mathlib.Tactic.Tauto

set_option autoImplicit false

namespace APFSib.ThePairIsTheTwoOutputs

open LawsOfForm
open APFSib.WhichMarksAtRest

/-- **1. Two readings that take every pair of sides at rest are not one reading twice, turned over or not.**
-/
theorem two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
    (r1 r2 g : Bool → (Fin 8 → Bool) → Bool)
    (h : ∀ x y : Bool, ∃ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s ∧ r1 a s = x ∧ r2 a s = y)
    (h1 : (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r1 a s = g a s) ∨
      (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r1 a s = !g a s))
    (h2 : (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r2 a s = g a s) ∨
      (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r2 a s = !g a s)) : False := by
  rcases h1 with H1 | H1 <;> rcases h2 with H2 | H2
  · obtain ⟨a, s, hs, e1, e2⟩ := h true false
    have t1 : g a s = true := (H1 a s hs).symm.trans e1
    have t2 : g a s = false := (H2 a s hs).symm.trans e2
    exact absurd (t1.symm.trans t2) (by decide)
  · obtain ⟨a, s, hs, e1, e2⟩ := h true true
    have t1 : g a s = true := (H1 a s hs).symm.trans e1
    have t2 : (!g a s) = true := (H2 a s hs).symm.trans e2
    rw [t1] at t2
    exact absurd t2 (by decide)
  · obtain ⟨a, s, hs, e1, e2⟩ := h true true
    have t1 : (!g a s) = true := (H1 a s hs).symm.trans e1
    have t2 : g a s = true := (H2 a s hs).symm.trans e2
    rw [t2] at t1
    exact absurd t1 (by decide)
  · obtain ⟨a, s, hs, e1, e2⟩ := h true false
    have t1 : (!g a s) = true := (H1 a s hs).symm.trans e1
    have t2 : (!g a s) = false := (H2 a s hs).symm.trans e2
    exact absurd (t1.symm.trans t2) (by decide)

/-- **2. The pair is the two outputs, one each, up to turning either over.** Take two readings, of any kind,
that take every pair of sides at rest. Let a knock leave each of them reading as one of the two before it,
turned over or not. Then one reads at rest as marker 3 and the other as marker 7, each turned over or not. -/
theorem two_readings_that_take_every_pair_of_sides_at_rest_and_that_a_knock_rearranges_are_the_two_outputs_one_each_up_to_turning_either_over
    (r1 r2 : Bool → (Fin 8 → Bool) → Bool)
    (h : ∀ x y : Bool, ∃ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s ∧ r1 a s = x ∧ r2 a s = y)
    (hK1 :
      (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r1 (!a) (settle eightStep (!a) 4 s) = r1 a s) ∨
        (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r1 (!a) (settle eightStep (!a) 4 s) = !r1 a s) ∨
        (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r1 (!a) (settle eightStep (!a) 4 s) = r2 a s) ∨
        (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r1 (!a) (settle eightStep (!a) 4 s) = !r2 a s))
    (hK2 :
      (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r2 (!a) (settle eightStep (!a) 4 s) = r1 a s) ∨
        (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r2 (!a) (settle eightStep (!a) 4 s) = !r1 a s) ∨
        (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r2 (!a) (settle eightStep (!a) 4 s) = r2 a s) ∨
        (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
          r2 (!a) (settle eightStep (!a) 4 s) = !r2 a s)) :
    (((∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r1 a s = s 3) ∨
          (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r1 a s = !s 3)) ∧
        ((∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r2 a s = s 7) ∨
          (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r2 a s = !s 7))) ∨
      (((∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r1 a s = s 7) ∨
          (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r1 a s = !s 7)) ∧
        ((∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r2 a s = s 3) ∨
          (∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s → r2 a s = !s 3))) := by
  have A :=
    two_readings_that_take_every_pair_of_sides_at_rest_and_that_a_knock_rearranges_with_turnings_over_are_the_two_outputs_up_to_turning_over
      r1 r2 h hK1 hK2
  have h' : ∀ x y : Bool, ∃ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s ∧ r2 a s = x ∧ r1 a s = y :=
    fun x y => by
      obtain ⟨a, s, hs, e1, e2⟩ := h y x
      exact ⟨a, s, hs, e2, e1⟩
  have B :=
    two_readings_that_take_every_pair_of_sides_at_rest_and_that_a_knock_rearranges_with_turnings_over_are_the_two_outputs_up_to_turning_over
      r2 r1 h' (by tauto) (by tauto)
  rcases A with a | a | a | a <;> rcases B with b | b | b | b
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 3) h (Or.inl a) (Or.inl b)).elim
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 3) h (Or.inl a) (Or.inr b)).elim
  · exact Or.inl ⟨Or.inl a, Or.inl b⟩
  · exact Or.inl ⟨Or.inl a, Or.inr b⟩
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 3) h (Or.inr a) (Or.inl b)).elim
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 3) h (Or.inr a) (Or.inr b)).elim
  · exact Or.inl ⟨Or.inr a, Or.inl b⟩
  · exact Or.inl ⟨Or.inr a, Or.inr b⟩
  · exact Or.inr ⟨Or.inl a, Or.inl b⟩
  · exact Or.inr ⟨Or.inl a, Or.inr b⟩
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 7) h (Or.inl a) (Or.inl b)).elim
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 7) h (Or.inl a) (Or.inr b)).elim
  · exact Or.inr ⟨Or.inr a, Or.inl b⟩
  · exact Or.inr ⟨Or.inr a, Or.inr b⟩
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 7) h (Or.inr a) (Or.inl b)).elim
  · exact (two_readings_that_take_every_pair_of_sides_at_rest_are_not_one_reading_twice_turned_over_or_not
      r1 r2 (fun _ s => s 7) h (Or.inr a) (Or.inr b)).elim

end APFSib.ThePairIsTheTwoOutputs
