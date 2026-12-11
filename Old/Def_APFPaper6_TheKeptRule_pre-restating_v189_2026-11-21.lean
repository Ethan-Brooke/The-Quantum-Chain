/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TheKeptRule
title: Data for the turn rule with two directions whose signs are set by going back: the numbers of its three moves, its pair total, its table on a pattern, and the table times its mirror for any choice of signs on the corners
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 11:32 HST: "I rule yes, let’s get this corrected, get it into lean and
 discuss implications and next steps both to preserve work and to continue the research"
 (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19).
 Def_APFPaper6_PairsOfWays (pass 63), whose headings, moves and sums are used; Def_APFPaper6_TurnRule.
standing: SUPPLIED. Bare data. It meets no declared form. The rule of pass 60 is not changed or removed by
 this file: its definitions stay as they were, under their names.
statement: moveNumK is the number a move multiplies by under the rule kept here: one for straight on,
 (1, 1) for a left corner, (-1, 1) for a right corner. pairTotalK is the pair total of pass 63 with those
 numbers. tableStepK is one record of that rule on a pattern of four numbers at a place. sgn b is minus
 one if b and one if not. ofFour makes a choice of four signs, one for each heading. cornerS sL sR h d is
 the number for going from the heading h to the heading d when the left corner at h carries the sign
 sL h and the right corner the sign sR h: one for straight on, the sign times (1, 1) for the left, the
 sign times (1, -1) for the right, nothing for turning straight back. sum4 adds over the four headings.
 gramS sL sR h g is the table times its mirror at the headings h and g: over every heading d, the mirror
 of the number from h to d times the number from g to d.
-/
import Definitions.Def_APFPaper6_PairsOfWays

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The number a move multiplies a way's number by, under the rule whose signs are set by going back. -/
def moveNumK : Move → ℤ × ℤ
  | .straight => (1, 0)
  | .left => (1, 1)
  | .right => (-1, 1)

/-- The pair total of pass 63 under the rule kept here. -/
def pairTotalK : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → ℤ × ℤ → Dir4 → Dir4 → ℤ × ℤ
  | 0, f, a, b, h, g => if h = g ∧ a = b then (f a h, 0) else (0, 0)
  | t + 1, f, a, b, h, g =>
    sum3 (fun m => sum3 (fun n =>
      gmul (gmul (gconj (moveNumK m)) (moveNumK n))
        (pairTotalK t f (stepTo a (moveDir m h)) (stepTo b (moveDir n g)) (moveDir m h) (moveDir n g))))

/-- One record of the rule kept here on a pattern at a place: each heading gets its own number, the
number of the heading a left corner comes from times (1, 1), and the number of the heading a right
corner comes from times (-1, 1). -/
def tableStepK (x : Headings) : Headings where
  east := (x.east.1 + (gmul (1, 1) x.south).1 + (gmul (-1, 1) x.north).1,
    x.east.2 + (gmul (1, 1) x.south).2 + (gmul (-1, 1) x.north).2)
  north := (x.north.1 + (gmul (1, 1) x.east).1 + (gmul (-1, 1) x.west).1,
    x.north.2 + (gmul (1, 1) x.east).2 + (gmul (-1, 1) x.west).2)
  west := (x.west.1 + (gmul (1, 1) x.north).1 + (gmul (-1, 1) x.south).1,
    x.west.2 + (gmul (1, 1) x.north).2 + (gmul (-1, 1) x.south).2)
  south := (x.south.1 + (gmul (1, 1) x.west).1 + (gmul (-1, 1) x.east).1,
    x.south.2 + (gmul (1, 1) x.west).2 + (gmul (-1, 1) x.east).2)

/-- Minus one if `b`, one if not. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- A choice of four signs, one for each heading. -/
def ofFour (e n w s : Bool) : Dir4 → Bool
  | .east => e
  | .north => n
  | .west => w
  | .south => s

/-- The number for going from the heading `h` to the heading `d`, with a sign on each corner. -/
def cornerS (sL sR : Dir4 → Bool) (h d : Dir4) : ℤ × ℤ :=
  if d = h then (1, 0)
  else if d = moveDir Move.left h then (sgn (sL h), sgn (sL h))
  else if d = moveDir Move.right h then (sgn (sR h), -sgn (sR h))
  else (0, 0)

/-- The sum of a quantity over the four headings. -/
def sum4 (F : Dir4 → ℤ × ℤ) : ℤ × ℤ :=
  ((F .east).1 + (F .north).1 + (F .west).1 + (F .south).1,
    (F .east).2 + (F .north).2 + (F .west).2 + (F .south).2)

/-- The table times its mirror, at two headings, for a choice of signs on the corners. -/
def gramS (sL sR : Dir4 → Bool) (h g : Dir4) : ℤ × ℤ :=
  sum4 (fun d => gmul (gconj (cornerS sL sR h d)) (cornerS sL sR g d))

end APFPaper6.TurnRule
