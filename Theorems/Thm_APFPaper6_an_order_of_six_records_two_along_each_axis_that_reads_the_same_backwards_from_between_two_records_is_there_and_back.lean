/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_an_order_of_six_records_two_along_each_axis_that_reads_the_same_backwards_from_between_two_records_is_there_and_back
title: An order of six records, two along each of three axes, that reads the same backwards from a boundary between two records is one axis, a second, the third, the third, the second, the first; an order that read backwards is the same repeating order has its mirror between two records or at a record; and a number about one axis on both sides of the unit of another axis is that unit times the size of the number
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 16:18 HST, to this seat's question "Do you accept the rewording of
 mismatch 4?": "yes, then proceed as advised". A ruling on mismatch 4 and a direction. The advice
 was to go back to the main line and derive what is still supplied, the order of the axes first.
 His ruling of 2026-11-19 11:32 HST, as this seat recorded it: one record of the turn rule is a
 process that keeps no record, so the rule read backwards undoes the rule. Pass 74, where this seat
 took that one step further than it was ruled and supplied that the axes are taken there and back.
 Def_APFPaper6_TurnRule3, where the product of two numbers of ways is.
consumes_inputs: none.
statement: the three axes are written as the three members of Fin 3.
 (an_order_of_six_records_two_along_each_axis_that_reads_the_same_backwards_is_there_and_back) for
 six axes in a row with each axis twice among them: if the row read backwards is the same row, then
 the fourth is the third, the fifth is the second, the sixth is the first, and the first three are
 three different axes.
 (an_order_that_read_backwards_is_the_same_repeating_order_has_its_mirror_between_two_records_or_at_a_record)
 for six axes in a row with each axis twice among them: if the row read backwards is the row begun
 at one of its six places, then one of six things holds. Three are a mirror between two records:
 the row begun at its first, its second or its third place reads the same backwards. Three are a
 mirror at a record: two places three apart hold the same axis, and the places on either side of
 them match in pairs.
 (a_number_about_the_first_axis_on_both_sides_of_the_unit_of_the_second_is_that_unit_times_its_size)
 and (a_number_about_the_third_axis_on_both_sides_of_the_unit_of_the_second_is_that_unit_times_its_size)
 for whole numbers c and s: the number with plain part c and part s along one axis, times the unit
 of the second axis, times the same number again, is the unit of the second axis times c c + s s.
 (with_the_unit_of_the_second_axis_at_both_mirror_records_a_cycle_is_a_plain_number) for whole
 numbers c, s, d, t: first axis, second, first, third, second, third, with the unit of the second
 axis at both of its records, multiplies to minus (c c + s s) (d d + t t), with no other part.
 (there_and_back_with_the_unit_of_the_second_axis_at_both_its_records_is_not_a_plain_number_in_one_case)
 first axis, second, third, third, second, first, with the unit of the second axis at both of its
 records and plain part one and part one along its axis in the other four, multiplies to four along
 the third axis.
reading: the order on file is the only kind that reads the same backwards from between two records.
 The one other kind that reads the same backwards as a repeating order has its mirror in the middle
 of a record. BY HAND: a wave with a quarter turn a hop along an axis has the unit of that axis as
 its record there, so in that other kind every such wave is only reversed by a cycle, whatever its
 other wave numbers, and a pattern made of such waves keeps its shape along the other two axes.
 BY MACHINE that is a whole plane of wave numbers, a wave near it moves along the mirror axis only,
 and the order on file has no such plane on the grids looked at.
not_claimed: that the cycle has to read the same backwards from between two records: that is this
 seat's supplied condition of pass 74, not ruled. That a cycle is six records, two along each axis:
 supplied. The count of ninety orders and thirty-six, and the five kinds: by machine. That a wave
 with a quarter turn a hop has the unit of the axis as its record: by hand; no wave of a set length
 is in Lean. The last theorem is one case, not every case. That the rule on file is the ledger's
 rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem an_order_of_six_records_two_along_each_axis_that_reads_the_same_backwards_is_there_and_back :
    ∀ a b c d e f : Fin 3, (∀ t : Fin 3, [a, b, c, d, e, f].count t = 2) →
      [f, e, d, c, b, a] = [a, b, c, d, e, f] →
      d = c ∧ e = b ∧ f = a ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  decide +kernel

theorem an_order_that_read_backwards_is_the_same_repeating_order_has_its_mirror_between_two_records_or_at_a_record :
    ∀ a b c d e f : Fin 3, (∀ t : Fin 3, [a, b, c, d, e, f].count t = 2) →
      ([f, e, d, c, b, a] = [a, b, c, d, e, f] ∨ [f, e, d, c, b, a] = [b, c, d, e, f, a] ∨
        [f, e, d, c, b, a] = [c, d, e, f, a, b] ∨ [f, e, d, c, b, a] = [d, e, f, a, b, c] ∨
        [f, e, d, c, b, a] = [e, f, a, b, c, d] ∨ [f, e, d, c, b, a] = [f, a, b, c, d, e]) →
      ((d = c ∧ e = b ∧ f = a) ∨ (a = b ∧ f = c ∧ e = d) ∨ (b = c ∧ a = d ∧ f = e)) ∨
        ((a = d ∧ b = f ∧ c = e) ∨ (b = e ∧ a = c ∧ f = d) ∨ (c = f ∧ b = d ∧ a = e)) := by
  have h1 : ∀ a b c d e f : Fin 3, (∀ t : Fin 3, [a, b, c, d, e, f].count t = 2) →
      [f, e, d, c, b, a] = [b, c, d, e, f, a] → a = d ∧ b = f ∧ c = e := by
    decide +kernel
  have h3 : ∀ a b c d e f : Fin 3, (∀ t : Fin 3, [a, b, c, d, e, f].count t = 2) →
      [f, e, d, c, b, a] = [d, e, f, a, b, c] → b = e ∧ a = c ∧ f = d := by
    decide +kernel
  have h5 : ∀ a b c d e f : Fin 3, (∀ t : Fin 3, [a, b, c, d, e, f].count t = 2) →
      [f, e, d, c, b, a] = [f, a, b, c, d, e] → c = f ∧ b = d ∧ a = e := by
    decide +kernel
  intro a b c d e f hc hr
  rcases hr with h | h | h | h | h | h
  · simp only [List.cons.injEq, and_true] at h
    exact Or.inl (Or.inl ⟨h.2.2.1, h.2.1, h.1⟩)
  · exact Or.inr (Or.inl (h1 a b c d e f hc h))
  · simp only [List.cons.injEq, and_true] at h
    exact Or.inl (Or.inr (Or.inl ⟨h.2.2.2.2.2, h.1, h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inl (h3 a b c d e f hc h)))
  · simp only [List.cons.injEq, and_true] at h
    exact Or.inl (Or.inr (Or.inr ⟨h.2.2.2.2.1, h.2.2.2.2.2, h.1⟩))
  · exact Or.inr (Or.inr (Or.inr (h5 a b c d e f hc h)))

theorem a_number_about_the_first_axis_on_both_sides_of_the_unit_of_the_second_is_that_unit_times_its_size
    (c s : ℤ) :
    qmul (qmul ⟨c, s, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨c, s, 0, 0⟩ = ⟨0, 0, c * c + s * s, 0⟩ := by
  ext <;> simp only [qmul] <;> ring

theorem a_number_about_the_third_axis_on_both_sides_of_the_unit_of_the_second_is_that_unit_times_its_size
    (c s : ℤ) :
    qmul (qmul ⟨c, 0, 0, s⟩ ⟨0, 0, 1, 0⟩) ⟨c, 0, 0, s⟩ = ⟨0, 0, c * c + s * s, 0⟩ := by
  ext <;> simp only [qmul] <;> ring

theorem with_the_unit_of_the_second_axis_at_both_mirror_records_a_cycle_is_a_plain_number
    (c s d t : ℤ) :
    qmul (qmul (qmul ⟨d, 0, 0, t⟩ ⟨0, 0, 1, 0⟩) ⟨d, 0, 0, t⟩)
        (qmul (qmul ⟨c, s, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨c, s, 0, 0⟩) =
      ⟨-((c * c + s * s) * (d * d + t * t)), 0, 0, 0⟩ := by
  ext <;> simp only [qmul] <;> ring

theorem there_and_back_with_the_unit_of_the_second_axis_at_both_its_records_is_not_a_plain_number_in_one_case :
    qmul ⟨1, 1, 0, 0⟩ (qmul ⟨0, 0, 1, 0⟩ (qmul ⟨1, 0, 0, 1⟩ (qmul ⟨1, 0, 0, 1⟩
        (qmul ⟨0, 0, 1, 0⟩ ⟨1, 1, 0, 0⟩)))) = ⟨0, 0, 0, 4⟩ := by
  ext <;> simp only [qmul] <;> ring

end APFPaper6.TurnRule3
