/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TurnRule3Headings
title: The turn rule with three directions of space, with the six headings named: the heading as one of six, its direction, the cross product of two directions, and the total of a quantity over all the ways of a given length from a place with a heading
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 07:40 HST (09:40 by his clock): "proceed", to this seat's "Next I would type the
 three-direction rate". Def_APFPaper6_TurnRule3 (pass 61), whose rule this is: straight on leaves a way's
 number as it is; a corner multiplies it, on the right, by the eighth turn about the corner's axis; no way
 turns straight back. There the heading was carried as a frame of three directions. Here the six headings
 are named and each corner's axis is written out. That the two definitions give the same totals is NOT
 typed. The cases below were written out by a script from the rule.
standing: SUPPLIED. Bare data. It meets no declared form. A way's number has four whole parts multiplied as
 quaternions are; that is this seat's choice and is not ruled.
statement: Heading is one of six: along or against each of three directions. headVec is its direction.
 cross is the usual cross product. turnTotal6 t f a h is the total, over every way of t records from the
 place a with heading h, of the way's number times f at its end.
-/
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One of the six headings. -/
inductive Heading where
  | px
  | mx
  | py
  | my
  | pz
  | mz

/-- The direction of a heading. -/
def headVec : Heading → V3
  | .px => ⟨1, 0, 0⟩
  | .mx => ⟨-1, 0, 0⟩
  | .py => ⟨0, 1, 0⟩
  | .my => ⟨0, -1, 0⟩
  | .pz => ⟨0, 0, 1⟩
  | .mz => ⟨0, 0, -1⟩

def cross (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- The total over the ways of `t` records from `a` with heading `h`. -/
def turnTotal6 : ℕ → (V3 → ℤ) → V3 → Heading → Num4
  | 0, f, a, _ => ⟨f a, 0, 0, 0⟩
  | t + 1, f, a, .px =>
    plus5 (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, 0, -1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, 0, 1, 0⟩)
  | t + 1, f, a, .mx =>
    plus5 (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, 0, 1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, 0, -1, 0⟩)
  | t + 1, f, a, .py =>
    plus5 (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, 1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, -1, 0, 0⟩)
  | t + 1, f, a, .my =>
    plus5 (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, -1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, 1, 0, 0⟩)
  | t + 1, f, a, .pz =>
    plus5 (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, 1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, -1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, -1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, 1, 0, 0⟩)
  | t + 1, f, a, .mz =>
    plus5 (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, -1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, 1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, 1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, -1, 0, 0⟩)

end APFPaper6.TurnRule3
