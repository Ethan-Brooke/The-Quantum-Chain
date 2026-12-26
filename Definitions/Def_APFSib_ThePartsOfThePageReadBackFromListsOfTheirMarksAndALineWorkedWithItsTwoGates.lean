/-
name: APFSib_ThePartsOfThePageReadBackFromListsOfTheirMarksAndALineWorkedWithItsTwoGates
title: The parts of the page read back from lists of their marks and a line worked with its two gates
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: both, ringOf, liftOf, gateOf, cellOf, l17, l19, l9, l17g, l19g, ringGateOf, liftGateOf, ownWith, moverWith. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_MarksThatTakeTheirTurnsAndAWayToFollowEveryOrderOut
import Theorems.Thm_APFSib_Marks_redrawn_in_any_order_with_none_left_out_for_ever_come_to_the_one_state_in_a_closed_list_that_has_nothing_left_to_change

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

/-- two parts taken together -/
def both {α β ι κ : Type} (f : α → ι → Bool) (g : β → κ → Bool) (x : α × β) : ι ⊕ κ → Bool := Sum.elim (f x.1) (g x.2)

def ringOf : List Bool → Ring
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16] => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
  | _ => ringRest (false, false)

def liftOf : List Bool → Lift
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18] => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩
  | _ => liftRest (false, false)

def gateOf : List Bool → Gate
  | [a0, a1] => ⟨a0, a1⟩
  | _ => ⟨true, false⟩

def cellOf : List Bool → Cell
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8] => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false⟩

abbrev l17 : List (Fin 17) := List.finRange 17

abbrev l19 : List (Fin 19) := List.finRange 19

abbrev l9 : List (Fin 9) := List.finRange 9

abbrev l17g : List (Fin 17 ⊕ Fin 2) := (List.finRange 17).map .inl ++ (List.finRange 2).map .inr

abbrev l19g : List (Fin 19 ⊕ Fin 2) := (List.finRange 19).map .inl ++ (List.finRange 2).map .inr

def ringGateOf (l : List Bool) : Ring × Gate := (ringOf (l.take 17), gateOf (l.drop 17))

def liftGateOf (l : List Bool) : Lift × Gate := (liftOf (l.take 19), gateOf (l.drop 19))

/-- a ring whose own line is worked, with the two marks of that line. No record stands in the way -/
def ownWith (pass : Bool) (x : Ring × Gate) : Ring × Gate := (ringStep true x.2.f .none x.1, ⟨cross [pass], cross [x.2.e, false]⟩)

/-- a mover at a ring whose line is worked, with the two marks of that line -/
def moverWith (pass : Bool) (x : Lift × Gate) : Lift × Gate := (liftStep true x.2.f blind x.1, ⟨cross [pass], cross [x.2.e, false]⟩)

end APFSib.AnyOrder
