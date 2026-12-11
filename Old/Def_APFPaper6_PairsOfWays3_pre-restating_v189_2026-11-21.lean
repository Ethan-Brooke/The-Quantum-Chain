/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_PairsOfWays3
title: Data for pairs of ways under the turn rule with three directions: the mirror of a number with four parts, the number one heading followed by another multiplies by, the sum over the six headings, and the pair total over two ways that end at the same place with the same heading
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 08:06 HST (10:06 by his clock): "proceed". Def_APFPaper6_TurnRule3Headings
 (pass 62) and Def_APFPaper6_TurnRule3 (pass 61), whose rule this is. Def_APFPaper6_PairsOfWays (this
 pass: the same with two directions).
standing: SUPPLIED. Bare data. It meets no declared form. A way's number has four whole parts multiplied
 as quaternions are; that is this seat's choice and is not ruled. That the weight where ways meet is this
 pair total, and that two ways meet only when they end at the same place with the same heading, are this
 seat's reading and choice, as with two directions.
statement: equality of two places, two numbers or two headings can be decided. qconj is the mirror of a
 number: the last three parts reversed. cornerNum h b is the number a way's number is multiplied by, on
 the right in the total, when heading h is followed by heading b: one for straight on, the eighth turn
 about the corner's axis for a corner, nothing for turning straight back. stepTo3 is the place one hop
 on. sum6 adds over the six headings. pairTotal3 t f a b h g is the total, over every way of t records
 from a with heading h and every way of t records from b with heading g that end at the same place with
 the same heading, of the mirror of the first way's number times the second way's number times f at
 that end.
-/
import Definitions.Def_APFPaper6_TurnRule3Headings
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

deriving instance DecidableEq for V3
deriving instance DecidableEq for Num4
deriving instance DecidableEq for Heading

/-- The mirror of a number with four parts. -/
def qconj (q : Num4) : Num4 := ⟨q.r, -q.x, -q.y, -q.z⟩

/-- The number a way's number is multiplied by when the heading `h` is followed by the heading `b`:
one for straight on, the eighth turn about the corner's axis for a corner, nothing for turning straight
back. -/
def cornerNum (h b : Heading) : Num4 :=
  if dot (headVec h) (headVec b) = -1 then ⟨0, 0, 0, 0⟩ else along 1 1 (cross (headVec h) (headVec b))

/-- The place one hop on along a heading. -/
def stepTo3 (a : V3) (b : Heading) : V3 :=
  ⟨a.x + (headVec b).x, a.y + (headVec b).y, a.z + (headVec b).z⟩

/-- The sum of a quantity over the six headings. -/
def sum6 (F : Heading → Num4) : Num4 :=
  ⟨(F .px).r + (F .mx).r + (F .py).r + (F .my).r + (F .pz).r + (F .mz).r,
    (F .px).x + (F .mx).x + (F .py).x + (F .my).x + (F .pz).x + (F .mz).x,
    (F .px).y + (F .mx).y + (F .py).y + (F .my).y + (F .pz).y + (F .mz).y,
    (F .px).z + (F .mx).z + (F .py).z + (F .my).z + (F .pz).z + (F .mz).z⟩

/-- The pair total with three directions: over every way of `t` records from `a` with heading `h` and
every way of `t` records from `b` with heading `g` that end at the same place with the same heading, the
mirror of the first way's number times the second way's number times `f` at that end. -/
def pairTotal3 : ℕ → (V3 → Heading → ℤ) → V3 → V3 → Heading → Heading → Num4
  | 0, f, a, b, h, g => if h = g ∧ a = b then ⟨f a h, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | t + 1, f, a, b, h, g =>
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNum h m)) (pairTotal3 t f (stepTo3 a m) (stepTo3 b n) m n)) (cornerNum g n)))

end APFPaper6.TurnRule3
