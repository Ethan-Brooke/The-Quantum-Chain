/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_quarter_turn_of_the_grid_comes_back_and_the_three_four_five_turn_never_does
title: The turn in place by one plus the unit of the second axis, done four times, is a plain number; the turn in place by two plus the unit of the first axis, done any number of times, is never a plain number
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:53 HST: "we need to resolve the conflict". A direction; no ruling.
 The conflict is between his ruling of 2026-11-16 16:41 HST, a hold's rearrangement is a
 permutation of the distinctions, and his ruling of 2026-11-20 17:50 HST, a turn in place is a
 hold. The other seat's Thm_APFPaper5_K2_holds_are_table_symmetries, as its hand-off describes it:
 what the definition of a hold allows is a finite group, each member returns.
consumes_inputs: none.
statement: (the_quarter_turn_of_the_grid_done_four_times_is_a_plain_number) the number with plain
 part one and second part one, multiplied by itself four times over, is minus four with no other
 part.
 (the_three_four_five_turn_done_any_number_of_times_is_never_a_plain_number) for every n, the
 number one multiplied n plus one times from the near side by the number with plain part two and
 first part one has a first part that five does not divide. So it is never nothing.
reading: a turn that rearranges a finite list comes back after some repeats. The grid's quarter
 turn does. The 3-4-5 turn never does, so it rearranges no finite list of directions it moves.
not_claimed: that every turn in place that comes back is a hold as defined. That the 3-4-5 turn is
 not a hold in any sense the author may give the word. Anything about a family of finer contexts.
 That the rule on file is the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_quarter_turn_of_the_grid_done_four_times_is_a_plain_number :
    qmul ⟨1, 0, 1, 0⟩ (qmul ⟨1, 0, 1, 0⟩ (qmul ⟨1, 0, 1, 0⟩ ⟨1, 0, 1, 0⟩)) = ⟨-4, 0, 0, 0⟩ := by
  ext <;> simp only [qmul] <;> ring

theorem the_three_four_five_turn_done_any_number_of_times_is_never_a_plain_number (n : ℕ) :
    ((fun q : Num4 => qmul ⟨2, 1, 0, 0⟩ q)^[n + 1] ⟨1, 0, 0, 0⟩).x % 5 ≠ 0 := by
  have key : ∀ m : ℕ,
      ((fun q : Num4 => qmul ⟨2, 1, 0, 0⟩ q)^[m + 1] ⟨1, 0, 0, 0⟩).r % 5 =
          (2 * ((fun q : Num4 => qmul ⟨2, 1, 0, 0⟩ q)^[m + 1] ⟨1, 0, 0, 0⟩).x) % 5 ∧
        ((fun q : Num4 => qmul ⟨2, 1, 0, 0⟩ q)^[m + 1] ⟨1, 0, 0, 0⟩).x % 5 ≠ 0 := by
    intro m
    induction m with
    | zero => simp [qmul]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      generalize (fun q : Num4 => qmul ⟨2, 1, 0, 0⟩ q)^[k + 1] ⟨1, 0, 0, 0⟩ = P at ih ⊢
      simp only [qmul]
      omega
  exact (key n).2

end APFPaper6.TurnRule3
