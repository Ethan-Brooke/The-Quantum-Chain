/-
name: APFSib_a_ring_at_a_place_of_two_that_speaks_of_no_one_alone_is_everybodys_or_nobodys_and_everybodys_reads_the_sum_and_the_difference_is_never_among_them
title: A ring at a place of two that speaks of no one alone is everybody's or nobody's, and everybody's reads the sum, and the difference is never among them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from "both are there", Closet c4acdf87d, 23 December 2026, on the author's words to him of 10:05 to 10:14; research, carried under record 196. Definitions are placed apart from theorems. No
 statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A ring is the first's own or not, and the second's own or not, and in one's own step what is one's own takes one step and all else stays (record 247).
 1. of_no_one_alone_is_everybodys_or_nobodys: it speaks of neither alone exactly when it is of both or of neither.
 2. everybodys_reads_the_sum_and_nobodys_stays, it_is_never_the_difference, held_it_is_everybodys.
note: That every ring at the place is somebody's own or nobody's, in the sense of record 247, is asked. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhereARingIsAfterTheStepsOfTwoByWhoseOwnItIs

set_option autoImplicit false

namespace APFSib.Everybodys

/-- **1. Of no one alone is everybody's or nobody's.** -/
theorem of_no_one_alone_is_everybodys_or_nobodys (p q : Bool) : OfNoOneAlone p q ↔ p = q := by
  constructor
  · rintro ⟨h, k⟩
    obtain ⟨b, hb⟩ := h 1
    obtain ⟨a, ha⟩ := k 1
    have one : (1 : ZMod 4) ≠ 0 := by decide
    cases p <;> cases q
    · rfl
    · exact absurd (by simpa [after] using ha) one
    · exact absurd (by simpa [after] using hb) one
    · rfl
  · rintro rfl
    cases p
    · exact ⟨fun _ => ⟨0, by simp [after]⟩, fun _ => ⟨0, by simp [after]⟩⟩
    · have four : ∀ n : ℕ, (n : ZMod 4) + ((3 * n : ℕ) : ZMod 4) = 0 := fun n => by
        have z : (4 : ZMod 4) = 0 := rfl
        push_cast
        rw [show (n : ZMod 4) + 3 * n = 4 * n by ring, z, zero_mul]
      exact ⟨fun a => ⟨3 * a, by simpa [after] using four a⟩, fun b => ⟨3 * b, by simpa [after, add_comm] using four b⟩⟩

/-- **2. Everybody's turns with every step, and reads the sum. Nobody's is moved by no step.** -/
theorem everybodys_reads_the_sum_and_nobodys_stays (a b : ℕ) (x : ZMod 4) :
    after true true a b x = x + ((a + b : ℕ) : ZMod 4) ∧ after false false a b x = x := by
  constructor <;> simp [after, add_assoc]

/-- **3. It is never the difference.** No ring goes forward for the one and back for the other. -/
theorem it_is_never_the_difference (p q : Bool) : ¬ ∀ a b : ℕ, after p q a b 0 = (a : ZMod 4) - b := by
  intro h
  have := h 0 1
  revert this; cases p <;> cases q <;> simp [after] <;> decide

/-- **4. So a ring of no one alone that some step moves is everybody's.** -/
theorem held_it_is_everybodys (p q : Bool) (h : OfNoOneAlone p q) (m : ∃ a b, after p q a b 0 ≠ 0) : p = true ∧ q = true := by
  obtain rfl := (of_no_one_alone_is_everybodys_or_nobodys p q).1 h
  obtain ⟨a, b, m⟩ := m
  cases p
  · exact absurd (by simp [after]) m
  · exact ⟨rfl, rfl⟩

end APFSib.Everybodys
