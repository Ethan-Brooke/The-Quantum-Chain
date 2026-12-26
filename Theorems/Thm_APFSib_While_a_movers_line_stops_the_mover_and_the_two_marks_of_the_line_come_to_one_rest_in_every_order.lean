/-
name: APFSib_While_a_movers_line_stops_the_mover_and_the_two_marks_of_the_line_come_to_one_rest_in_every_order
title: While a movers line stops the mover and the two marks of the line come to one rest in every order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For each of the four outputs.
 Proved here: mover_stop_tt, mover_stop_tf, mover_stop_ft, mover_stop_ff, mover_stop.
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

theorem mover_stop_tt : Checked (fun x => l19g.map (both liftMarks gateMarks (moverWith false (liftGateOf x)))) 10 (l19g.map (both liftMarks gateMarks (liftPassed (true, true), ⟨false, true⟩)))
    (l19g.map (both liftMarks gateMarks (liftStopped (true, true), ⟨true, false⟩))) = true := by decide +kernel

theorem mover_stop_tf : Checked (fun x => l19g.map (both liftMarks gateMarks (moverWith false (liftGateOf x)))) 10 (l19g.map (both liftMarks gateMarks (liftPassed (true, false), ⟨false, true⟩)))
    (l19g.map (both liftMarks gateMarks (liftStopped (true, false), ⟨true, false⟩))) = true := by decide +kernel

theorem mover_stop_ft : Checked (fun x => l19g.map (both liftMarks gateMarks (moverWith false (liftGateOf x)))) 10 (l19g.map (both liftMarks gateMarks (liftPassed (false, true), ⟨false, true⟩)))
    (l19g.map (both liftMarks gateMarks (liftStopped (false, true), ⟨true, false⟩))) = true := by decide +kernel

theorem mover_stop_ff : Checked (fun x => l19g.map (both liftMarks gateMarks (moverWith false (liftGateOf x)))) 10 (l19g.map (both liftMarks gateMarks (liftPassed (false, false), ⟨false, true⟩)))
    (l19g.map (both liftMarks gateMarks (liftStopped (false, false), ⟨true, false⟩))) = true := by decide +kernel

theorem mover_stop : ∀ q : Out, Checked (fun x => l19g.map (both liftMarks gateMarks (moverWith false (liftGateOf x)))) 10 (l19g.map (both liftMarks gateMarks (liftPassed q, ⟨false, true⟩)))
    (l19g.map (both liftMarks gateMarks (liftStopped q, ⟨true, false⟩))) = true
  | (true, true) => mover_stop_tt
  | (true, false) => mover_stop_tf
  | (false, true) => mover_stop_ft
  | (false, false) => mover_stop_ff

end APFSib.AnyOrder
