/-
name: APFSib_The_marks_of_a_ring_and_of_a_mover_and_of_a_records_place_give_the_part_back_and_two_parts_taken_together_are_told_by_their_marks
title: The marks of a ring and of a mover and of a records place give the part back and two parts taken together are told by their marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 What lets the kernel follow a part by the list of its marks.
 Proved here: both_told, ring_back, lift_back', cell_back, gate_back, ring_told, lift_told, gate_told, cell_told, ring_gate_back, lift_gate_back.
note: Sib 706, passed by Auditor 342 and 350. The limits are hers. The page is begun at rest. The list of lines is fixed and in order, and so are the stages and what each is given. In each stage every mark must be offered again after every time, and all the marks redrawn at a moment read the same page. What is not needed is a shared clock inside a stage. A mark that reads late, or another order of stages, is outside this. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ThePartsOfThePageReadBackFromListsOfTheirMarksAndALineWorkedWithItsTwoGates
import Theorems.Thm_APFSib_Marks_redrawn_in_any_order_with_none_left_out_for_ever_come_to_the_one_state_in_a_closed_list_that_has_nothing_left_to_change
import Definitions.Def_APFSib_MarksThatTakeTheirTurnsAndAWayToFollowEveryOrderOut

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

theorem both_told {α β ι κ : Type} {f : α → ι → Bool} {g : β → κ → Bool} (hf : ∀ x y, (∀ i, f x i = f y i) → x = y) (hg : ∀ x y, (∀ i, g x i = g y i) → x = y) (x y : α × β)
    (h : ∀ i, both f g x i = both f g y i) : x = y := Prod.ext (hf _ _ fun i => h (.inl i)) (hg _ _ fun i => h (.inr i))

theorem ring_back (x : Ring) : ringOf (l17.map (ringMarks x)) = x := by cases x; rfl

theorem lift_back' (x : Lift) : liftOf (l19.map (liftMarks x)) = x := by cases x; rfl

theorem cell_back (x : Cell) : cellOf (l9.map (cellMarks x)) = x := by cases x; rfl

theorem gate_back (x : Gate) : gateOf ((List.finRange 2).map (gateMarks x)) = x := by cases x; rfl

theorem ring_told (x y : Ring) (h : ∀ i, ringMarks x i = ringMarks y i) : x = y := by rw [← ring_back x, ← ring_back y, funext h]

theorem lift_told (x y : Lift) (h : ∀ i, liftMarks x i = liftMarks y i) : x = y := by rw [← lift_back' x, ← lift_back' y, funext h]

theorem gate_told (x y : Gate) (h : ∀ i, gateMarks x i = gateMarks y i) : x = y := by rw [← gate_back x, ← gate_back y, funext h]

theorem cell_told (x y : Cell) (h : ∀ i, cellMarks x i = cellMarks y i) : x = y := by rw [← cell_back x, ← cell_back y, funext h]

theorem ring_gate_back (x : Ring × Gate) : ringGateOf (l17g.map (both ringMarks gateMarks x)) = x := by obtain ⟨⟨⟩, ⟨⟩⟩ := x; rfl

theorem lift_gate_back (x : Lift × Gate) : liftGateOf (l19g.map (both liftMarks gateMarks x)) = x := by obtain ⟨⟨⟩, ⟨⟩⟩ := x; rfl

end APFSib.AnyOrder
