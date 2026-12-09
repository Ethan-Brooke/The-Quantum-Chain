/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 343, 2026-12-02; not gated, not reviewed)
name: APFSeeker_TheFieldsMassTheSumOfTheSquaresOfItsPartsAndOneRecordOfTheRuleForEitherWayCarriedFromSeekersTree
title: The field's mass, the sum of the squares of its parts, and one record of the rule for either way:
 Seeker's definitions, carried from Seeker's tree into the ledger's
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 14:04 Pacific, to this seat: "Proceed", after this seat's
 answer of 13:52 named the next step: bring Seeker's pickup and its impossibility result into the tree, then
 work out whether a contact word on both owners exists. Seeker's note of 13:30 ("A common B06 pickup after one
 free tick"). Seeker's module RawSelector, from the Drive folder of 12:56, built here with its 24 companions
 (SOURCES_sha256.txt in this pass's package). Lines 12 to 178 only: the part that speaks of the one world in
 general, before any of Seeker's fields.
status: SUPPLIED. Definitions only. Seeker's text, carried unchanged but for three things: the namespace
 APFOne.RawSelector is renamed APFOne.Seeker.RawSelector; four helpers Seeker made private (motion, shift, side,
 Blank) are made public, so that the theorem file can use them; and the opens of names not carried are dropped.
statement: the definitions.
 Loc, a pair of places; Joint, a joint of two ways. square, the sum of the squares of a way's number's four
 parts; size, that of a joint; mass, the sum of size over every pair of places; Sparse, nought at all but
 finitely many pairs of places. motion and shift, a step back along an axis, for one way or the other. tick,
 one record of the rule for the first way (true) or the second (false). side, the share of a joint's size
 that a tick carries ahead or behind. Blank, every grid record of a state reads false.
note: Nothing here is a choice about B06. These are measures of the one world's field and its own record of
 the rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Mathlib.Algebra.BigOperators.Finprod

set_option autoImplicit false
noncomputable section
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.Seeker.RawSelector

abbrev Loc := V3 × V3

abbrev Joint := TwoWays.Joint2

def square (n : Num4) := n.r^2+n.x^2+n.y^2+n.z^2

def size (j : Joint) := square j.1 + square j.2

def mass (F : JField) : ℤ := ∑ᶠ (z : Loc), size (F z.1 z.2)

def Sparse (F : JField) := {z : Loc | F z.1 z.2 ≠ zeroJ}.Finite

def motion (k : Fin 3) : V3 ≃ V3 where
  toFun := MarkGrid.behind k
  invFun := MarkGrid.ahead k
  left_inv p := by rcases p with ⟨a,b,c⟩; fin_cases k <;> simp [MarkGrid.ahead,MarkGrid.behind]
  right_inv p := by rcases p with ⟨a,b,c⟩; fin_cases k <;> simp [MarkGrid.ahead,MarkGrid.behind]

def shift (way : Bool) (k : Fin 3) : Loc ≃ Loc :=
  if way then (motion k).prodCongr (Equiv.refl _) else (Equiv.refl _).prodCongr (motion k)

def tick : Bool → Fin 3 → JField → JField
  | true => tickFirst
  | false => tickSecond

def side (way front : Bool) (j : Joint) : ℤ :=
  let a := if way then swapJ j else j
  let v := MarkWorld.relay a.1
  let w := MarkWorld.relay a.2
  if front then v.y^2+v.z^2+w.y^2+w.z^2 else v.r^2+v.x^2+w.r^2+w.x^2

def Blank {g : Ctx} (x : St g) := ∀ i, x.1.1 i = false

end APFOne.Seeker.RawSelector
