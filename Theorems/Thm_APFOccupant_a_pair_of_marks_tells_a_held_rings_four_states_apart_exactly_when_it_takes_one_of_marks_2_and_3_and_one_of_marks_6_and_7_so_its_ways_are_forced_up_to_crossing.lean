/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-11; not gated, not reviewed)
name: APFOccupant_a_pair_of_marks_tells_a_held_rings_four_states_apart_exactly_when_it_takes_one_of_marks_2_and_3_and_one_of_marks_6_and_7_so_its_ways_are_forced_up_to_crossing
title: A pair of marks tells a held ring's four states apart exactly when it takes one of marks 2 and 3 and one of marks 6 and 7, so its ways are forced up to crossing
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to the builder, 2026-12-11 20:54 Pacific: "c" (record 178), to the question "Which do you rule on
 call 1: A, B or C?" of the builder's tee-up (option C: call 1 removed by theorem, as record 147 asks, the
 uniqueness up to crossing typed, the Auditor to second it). This file types the finite evaluation row 527's
 statement 6 names and leaves untyped. Imported: the four held states (row 526) and row 527's theorems.
status: PROVED, by finite check over the four held states and the 64 ordered pairs of marks.
statement: in words.
 1. For any two marks i and j of a ring of eight, two held states that agree at both are one state exactly when one
    of the two marks is mark 2 or mark 3 and the other is mark 6 or mark 7. So the pairs of marks that tell a held
    ring's four states apart are (2, 6), (2, 7), (3, 6) and (3, 7), in either order, and no other pair.
 2. Every pair that tells them apart reads, on held states, marks 3 and 7 up to crossing: each of its two marks is
    either one of marks 3 and 7 or that mark crossed, one mark for each.
 3. Together with row 527 (no one mark tells them apart): what tells a held ring's states apart takes two marks,
    and the reading by marks 3 and 7, the reading the ways use (waysN), is the only one up to crossing each output
    and naming the two in either order.
note: What it shows. Record 141's sentence (call 8) reads a context's rings by "what tells its held states apart" and
 glosses that as a ring's ways; the gloss is call 1, reached in BASIS 53 only through the definitions numN and the
 place's number X, which read marks 3 and 7. This file proves that, on held rings, that reading is forced by what
 tells the held states apart, up to crossing and order; which crossing is named is a labelling the ends do not see
 (row 420). What is left of the gloss is the instruction to read a ring by what tells its held states apart, which
 is call 8's own clause. What it does not show. That a context is rings, or that rings are read so: those are call 8.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheFourHeldStatesOfASideAndRingAndTwoBooleanTestsForTheFiniteCheckThatFindsThem
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFOccupant.HeldRing

open LawsOfForm APFPaper5.K1.SideAndRing

theorem four_held_states_are_four :
    H1 ≠ H2 ∧ H1 ≠ H3 ∧ H1 ≠ H4 ∧ H2 ≠ H1 ∧ H2 ≠ H3 ∧ H2 ≠ H4 ∧
      H3 ≠ H1 ∧ H3 ≠ H2 ∧ H3 ≠ H4 ∧ H4 ≠ H1 ∧ H4 ≠ H2 ∧ H4 ≠ H3 :=
  ⟨ne_of_same_false _ _ d12, ne_of_same_false _ _ d13, ne_of_same_false _ _ d14,
    (ne_of_same_false _ _ d12).symm, ne_of_same_false _ _ d23, ne_of_same_false _ _ d24,
    (ne_of_same_false _ _ d13).symm, (ne_of_same_false _ _ d23).symm, ne_of_same_false _ _ d34,
    (ne_of_same_false _ _ d14).symm, (ne_of_same_false _ _ d24).symm, (ne_of_same_false _ _ d34).symm⟩

/-- **1. The pairs of marks that tell the four held states apart** are one of marks 2 and 3 with one of marks 6
and 7, in either order, and no other pair. -/
theorem a_pair_of_marks_tells_the_held_states_apart_iff (i j : Fin 8) :
    (∀ z z' : St, held z → held z' → z.2 i = z'.2 i → z.2 j = z'.2 j → z = z') ↔
      ((i = 2 ∨ i = 3) ∧ (j = 6 ∨ j = 7)) ∨ ((i = 6 ∨ i = 7) ∧ (j = 2 ∨ j = 3)) := by
  obtain ⟨n12, n13, n14, n21, n23, n24, n31, n32, n34, n41, n42, n43⟩ := four_held_states_are_four
  have e : (∀ z z' : St, held z → held z' → z.2 i = z'.2 i → z.2 j = z'.2 j → z = z') ↔
      ∀ z : St, held z → ∀ z' : St, held z' → z.2 i = z'.2 i → z.2 j = z'.2 j → z = z' :=
    ⟨fun h z hz z' hz' => h z z' hz hz', fun h z z' hz hz' => h z hz z' hz'⟩
  rw [e, forall_held]
  simp only [forall_held, n12, n13, n14, n21, n23, n24, n31, n32, n34, n41, n42, n43, imp_false,
    imp_self, true_and, and_true]
  clear e
  revert i j
  decide

/-- **2. Every pair that tells them apart reads marks 3 and 7, up to crossing.** -/
theorem every_pair_that_tells_them_apart_reads_marks_3_and_7_up_to_crossing (i j : Fin 8)
    (h : ∀ z z' : St, held z → held z' → z.2 i = z'.2 i → z.2 j = z'.2 j → z = z') :
    (∃ c d : Bool, ∀ z : St, held z → z.2 i = Bool.xor c (z.2 3) ∧ z.2 j = Bool.xor d (z.2 7)) ∨
      (∃ c d : Bool, ∀ z : St, held z → z.2 i = Bool.xor c (z.2 7) ∧ z.2 j = Bool.xor d (z.2 3)) := by
  rcases (a_pair_of_marks_tells_the_held_states_apart_iff i j).1 h with
    ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  · exact Or.inl ⟨true, true, by rw [forall_held]; decide⟩
  · exact Or.inl ⟨true, false, by rw [forall_held]; decide⟩
  · exact Or.inl ⟨false, true, by rw [forall_held]; decide⟩
  · exact Or.inl ⟨false, false, by rw [forall_held]; decide⟩
  · exact Or.inr ⟨true, true, by rw [forall_held]; decide⟩
  · exact Or.inr ⟨true, false, by rw [forall_held]; decide⟩
  · exact Or.inr ⟨false, true, by rw [forall_held]; decide⟩
  · exact Or.inr ⟨false, false, by rw [forall_held]; decide⟩

/-- **3. What tells a held ring's states apart takes two marks, and the ways' reading is the only one up to
crossing and order:** no one mark tells them apart (row 527), marks 3 and 7 do, and every pair of marks that does
reads marks 3 and 7 crossed or not, in one order or the other. -/
theorem what_tells_a_held_rings_states_apart_is_marks_3_and_7_up_to_crossing :
    (∀ i : Fin 8, ∃ z z' : St, held z ∧ held z' ∧ z ≠ z' ∧ z.2 i = z'.2 i) ∧
      (∀ z z' : St, held z → held z' → z.2 3 = z'.2 3 → z.2 7 = z'.2 7 → z = z') ∧
      (∀ i j : Fin 8, (∀ z z' : St, held z → held z' → z.2 i = z'.2 i → z.2 j = z'.2 j → z = z') →
        (∃ c d : Bool, ∀ z : St, held z → z.2 i = Bool.xor c (z.2 3) ∧ z.2 j = Bool.xor d (z.2 7)) ∨
          (∃ c d : Bool, ∀ z : St, held z → z.2 i = Bool.xor c (z.2 7) ∧ z.2 j = Bool.xor d (z.2 3))) :=
  ⟨no_one_mark_tells_them_apart, marks_3_and_7_tell_held_states_apart,
    every_pair_that_tells_them_apart_reads_marks_3_and_7_up_to_crossing⟩

end APFOccupant.HeldRing
