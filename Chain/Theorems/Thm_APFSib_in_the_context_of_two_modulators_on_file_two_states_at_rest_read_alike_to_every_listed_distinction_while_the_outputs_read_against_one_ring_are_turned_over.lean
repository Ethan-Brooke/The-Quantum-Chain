/-
name: APFSib_in_the_context_of_two_modulators_on_file_two_states_at_rest_read_alike_to_every_listed_distinction_while_the_outputs_read_against_one_ring_are_turned_over
title: In the context of two modulators on file, two states at rest read alike to every listed distinction, while the outputs read against one ring are turned over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Two states of the two modulators are given, each at rest: a step of either ring leaves every cell reading as it did.
 2. Every distinction that context lists reads the two alike. Yet the second ring's outputs, read against the first, are both turned
    over.
note: So K1 cannot be read from the list of that context as it stands: it lists the marks' sides, and P2's outputs are not on it. The context was built on 26 November, before P2 was installed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFourOutputsOfTheTwoModulatorsAndTwoStatesAtRest

set_option autoImplicit false

namespace APFSib.TheOccupantOnFile

open LawsOfForm APFMark.Inside APFOne APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

/-- Both are at rest: a step of either ring leaves every cell reading as it did. -/
theorem both_are_at_rest (over : Bool) (j : Fin 18) :
    value ((runWire (1, 17) (firstRingWire firstCellIn) (rest over)).2 j) = value ((rest over).2 j) ∧
      value ((runWire (1, 17) (secondRingWire secondCellIn) (rest over)).2 j) = value ((rest over).2 j) := by
  revert over j; decide

/-- **The occupant on file does not carry the outputs, and cannot.** In the context where it sits (the grid's first, with
the two modulators), the two states read alike to every distinction the context lists; yet the second ring's outputs,
read against the first, are both turned over. So no reading made from that list is the reading K1 needs. -/
theorem every_listed_distinction_reads_the_two_alike_and_the_outputs_read_against_one_ring_do_not :
    (∀ (d : Dist gTwo) (x y : APFOne.St gTwo), x.1 = y.1 → x.2 = rest false → y.2 = rest true → d.val x = d.val y) ∧
      ∀ b, readAgainst (n := 1) (outsOf (rest true)) (0, b) = !readAgainst (n := 1) (outsOf (rest false)) (0, b) := by
  constructor
  · rintro ⟨f, ⟨d, rfl⟩ | ⟨i, rfl⟩⟩ x y h1 h2 h3
    · show APFPaper6.TiedGrid.readSide _ d x.1 = APFPaper6.TiedGrid.readSide _ d y.1
      rw [h1]
    · show sideAt twoModulators.dims twoModulators.content i x.2 = sideAt twoModulators.dims twoModulators.content i y.2
      rw [h2, h3]
      show sideAt twoModulators.dims twoModulators.content i (rest false) =
        sideAt twoModulators.dims twoModulators.content i (rest true)
      revert i; decide
  · decide

end APFSib.TheOccupantOnFile
