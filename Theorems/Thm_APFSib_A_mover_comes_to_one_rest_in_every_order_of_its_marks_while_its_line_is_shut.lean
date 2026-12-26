/-
name: APFSib_A_mover_comes_to_one_rest_in_every_order_of_its_marks_while_its_line_is_shut
title: A mover comes to one rest in every order of its marks while its line is shut
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For each of the four outputs.
 Proved here: mover_shut_tt, mover_shut_tf, mover_shut_ft, mover_shut_ff, mover_shut.
note: Sib 706, passed by Auditor 342 and 350. The limits are hers. The page is begun at rest. The list of lines is fixed and in order, and so are the stages and what each is given. In each stage every mark must be offered again after every time, and all the marks redrawn at a moment read the same page. What is not needed is a shared clock inside a stage. A mark that reads late, or another order of stages, is outside this. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. The table was one theorem proved in one step. It is proved here by its four cases, for the memory limit, with the statement as it was. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_The_marks_of_a_ring_and_of_a_mover_and_of_a_records_place_give_the_part_back_and_two_parts_taken_together_are_told_by_their_marks
import Definitions.Def_APFSib_ThePartsOfThePageReadBackFromListsOfTheirMarksAndALineWorkedWithItsTwoGates

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

theorem mover_shut_tt : Checked (fun x => l19.map (liftMarks (liftStep true false blind (liftOf x)))) 6 (l19.map (liftMarks (liftRest (true, true)))) (l19.map (liftMarks (liftShut (true, true)))) = true := by decide +kernel

theorem mover_shut_tf : Checked (fun x => l19.map (liftMarks (liftStep true false blind (liftOf x)))) 6 (l19.map (liftMarks (liftRest (true, false)))) (l19.map (liftMarks (liftShut (true, false)))) = true := by decide +kernel

theorem mover_shut_ft : Checked (fun x => l19.map (liftMarks (liftStep true false blind (liftOf x)))) 6 (l19.map (liftMarks (liftRest (false, true)))) (l19.map (liftMarks (liftShut (false, true)))) = true := by decide +kernel

theorem mover_shut_ff : Checked (fun x => l19.map (liftMarks (liftStep true false blind (liftOf x)))) 6 (l19.map (liftMarks (liftRest (false, false)))) (l19.map (liftMarks (liftShut (false, false)))) = true := by decide +kernel

theorem mover_shut : ∀ q : Out, Checked (fun x => l19.map (liftMarks (liftStep true false blind (liftOf x)))) 6 (l19.map (liftMarks (liftRest q))) (l19.map (liftMarks (liftShut q))) = true
  | (true, true) => mover_shut_tt
  | (true, false) => mover_shut_tf
  | (false, true) => mover_shut_ft
  | (false, false) => mover_shut_ff

end APFSib.AnyOrder
