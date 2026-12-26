/-
name: APFSib_A_records_place_comes_to_one_rest_in_every_order_of_its_nine_marks_when_its_line_is_crossed_back
title: A records place comes to one rest in every order of its nine marks when its line is crossed back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For either state of the record and of its line, and each pair of outputs that it reads.
 Proved here: place_uncross_tt, place_uncross_tf, place_uncross_ft, place_uncross_ff, place_uncross.
note: Sib 706, passed by Auditor 342 and 350. The limits are hers. The page is begun at rest. The list of lines is fixed and in order, and so are the stages and what each is given. In each stage every mark must be offered again after every time, and all the marks redrawn at a moment read the same page. What is not needed is a shared clock inside a stage. A mark that reads late, or another order of stages, is outside this. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. The table was one theorem proved in one step. It is proved here by its four cases, for the memory limit, with the statement as it was. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_A_records_place_comes_to_one_rest_in_every_order_of_its_nine_marks_while_its_line_is_crossed
import Definitions.Def_APFSib_WhereARecordsPlaceRestsWhileItsLineIsCrossed

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

theorem place_uncross_tt : ∀ (p q : Out), Checked (fun x => l9.map (cellMarks (cellStep true false (ringRest p).seen (ringRest q).seen (cellOf x)))) 6 (l9.map (cellMarks (placeCrossed true true p q)))
    (l9.map (cellMarks (cellRest true (true || seenAs true p q) p q))) = true := by decide +kernel

theorem place_uncross_tf : ∀ (p q : Out), Checked (fun x => l9.map (cellMarks (cellStep true false (ringRest p).seen (ringRest q).seen (cellOf x)))) 6 (l9.map (cellMarks (placeCrossed true false p q)))
    (l9.map (cellMarks (cellRest true (false || seenAs true p q) p q))) = true := by decide +kernel

theorem place_uncross_ft : ∀ (p q : Out), Checked (fun x => l9.map (cellMarks (cellStep false false (ringRest p).seen (ringRest q).seen (cellOf x)))) 6 (l9.map (cellMarks (placeCrossed false true p q)))
    (l9.map (cellMarks (cellRest false (true || seenAs false p q) p q))) = true := by decide +kernel

theorem place_uncross_ff : ∀ (p q : Out), Checked (fun x => l9.map (cellMarks (cellStep false false (ringRest p).seen (ringRest q).seen (cellOf x)))) 6 (l9.map (cellMarks (placeCrossed false false p q)))
    (l9.map (cellMarks (cellRest false (false || seenAs false p q) p q))) = true := by decide +kernel

theorem place_uncross : ∀ (b κ : Bool) (p q : Out), Checked (fun x => l9.map (cellMarks (cellStep b false (ringRest p).seen (ringRest q).seen (cellOf x)))) 6 (l9.map (cellMarks (placeCrossed b κ p q)))
    (l9.map (cellMarks (cellRest b (κ || seenAs b p q) p q))) = true
  | true, true => place_uncross_tt
  | true, false => place_uncross_tf
  | false, true => place_uncross_ft
  | false, false => place_uncross_ff

end APFSib.AnyOrder
