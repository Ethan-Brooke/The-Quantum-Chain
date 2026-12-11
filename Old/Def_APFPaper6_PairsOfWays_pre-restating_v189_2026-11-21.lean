/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_PairsOfWays
title: Data for pairs of ways under the turn rule with two directions: the four headings named, the three moves of a way and their numbers, the mirror of a number, the total over ways with the headings named, and the pair total over two ways that end at the same place with the same heading
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 08:06 HST (10:06 by his clock): "proceed", to this seat's "The next step is
 still typing that the two forms of the three-direction rule agree, then the weight's spread."
 Def_APFPaper6_TurnRule (pass 60: the rule with two directions, whose gmul and turnTotal are used).
 The other seat's memos on its passes 137 and 141 (the pair count of ways), by their statements; its Lean
 was not available to this seat and nothing here is compared with it.
standing: SUPPLIED. Bare data. It meets no declared form. That the weight where ways meet is this pair
 total is this seat's reading: the weight at an end is the sum of the squares of the two parts of the
 total of the numbers of the ways that end there, and added over the ends that is the pair total of a
 start with itself. That reading is not typed, since no sum over places is defined here. That two ways
 meet only when they end at the same place with the same heading is this seat's choice.
statement: Dir4 is one of four headings; dirVec its direction. Move is straight, left or right; moveDir
 the heading after a move; moveNum the number a move multiplies by: one, (1, 1), (1, -1). gconj is the
 mirror of a number. stepTo is the place one hop on. sum3 adds over the three moves. rowSign is plus one
 for east and west and minus one for north and south. turnTotalD t f a d is the total over the ways of
 t records from the place a with heading d, of the way's number times f at its end. pairTotal t f a b h g
 is the total, over every way of t records from a with heading h and every way of t records from b with
 heading g that end at the same place with the same heading, of the mirror of the first way's number
 times the second way's number times f at that end.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- One of the four headings on a grid with two directions. -/
inductive Dir4 where
  | east
  | north
  | west
  | south
  deriving DecidableEq

def dirVec : Dir4 → ℤ × ℤ
  | .east => (1, 0)
  | .north => (0, 1)
  | .west => (-1, 0)
  | .south => (0, -1)

/-- What a way does at a record: go straight on, or take a corner to the left or to the right. -/
inductive Move where
  | straight
  | left
  | right

/-- The heading after a move. -/
def moveDir : Move → Dir4 → Dir4
  | .straight, d => d
  | .left, .east => .north
  | .left, .north => .west
  | .left, .west => .south
  | .left, .south => .east
  | .right, .east => .south
  | .right, .north => .east
  | .right, .west => .north
  | .right, .south => .west

/-- The number a move multiplies a way's number by. -/
def moveNum : Move → ℤ × ℤ
  | .straight => (1, 0)
  | .left => (1, 1)
  | .right => (1, -1)

/-- The mirror of a number. -/
def gconj (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

/-- The place one hop on along a heading. -/
def stepTo (a : ℤ × ℤ) (d : Dir4) : ℤ × ℤ := (a.1 + (dirVec d).1, a.2 + (dirVec d).2)

/-- The sum of a quantity over the three moves. -/
def sum3 (F : Move → ℤ × ℤ) : ℤ × ℤ :=
  ((F .straight).1 + (F .left).1 + (F .right).1, (F .straight).2 + (F .left).2 + (F .right).2)

/-- Plus one for a heading along the rows, minus one for a heading along the columns. -/
def rowSign : Dir4 → ℤ
  | .east => 1
  | .north => -1
  | .west => 1
  | .south => -1

/-- The total over the ways of `t` records from `a` with heading `d`, headings named. -/
def turnTotalD : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → Dir4 → ℤ × ℤ
  | 0, f, a, _ => (f a, 0)
  | t + 1, f, a, d =>
    sum3 (fun m => gmul (turnTotalD t f (stepTo a (moveDir m d)) (moveDir m d)) (moveNum m))

/-- The pair total: over every way of `t` records from `a` with heading `h` and every way of `t` records
from `b` with heading `g` that end at the same place with the same heading, the mirror of the first
way's number times the second way's number times `f` at that end. -/
def pairTotal : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → ℤ × ℤ → Dir4 → Dir4 → ℤ × ℤ
  | 0, f, a, b, h, g => if h = g ∧ a = b then (f a h, 0) else (0, 0)
  | t + 1, f, a, b, h, g =>
    sum3 (fun m => sum3 (fun n =>
      gmul (gmul (gconj (moveNum m)) (moveNum n))
        (pairTotal t f (stepTo a (moveDir m h)) (stepTo b (moveDir n g)) (moveDir m h) (moveDir n g))))

end APFPaper6.TurnRule
