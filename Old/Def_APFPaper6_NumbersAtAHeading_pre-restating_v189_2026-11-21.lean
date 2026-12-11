/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_NumbersAtAHeading
title: Data for the choice of which ways meet, with two directions: the four lines of numbers an eighth of a turn apart, the total over ways read at the end's place and heading, and the pair total when two ways meet at a place whatever their headings
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 09:12 HST (11:12 by his clock): "tee up the choice", the choice being this
 seat's question of 08:38 HST: "Do two ways that reach the same place with different headings meet, or only
 ways with the same heading?" Def_APFPaper6_PairsOfWays (pass 63), Def_APFPaper6_TurnRule (pass 60).
standing: SUPPLIED. Bare data. It meets no declared form. Which ways meet is not ruled; both pair totals
 are defined so that the two answers can be set side by side.
statement: headingIndex counts the four headings round to the left from east. lineIndex s e is the number
 of quarter turns to the left that carry heading s to heading e. OnLine k z says the number z lies on
 line k: no second part, equal parts, no first part, or opposite parts; the four lines are an eighth of a
 turn apart. turnTotalH t f a d is the total over the ways of t records from the place a with heading d,
 of the way's number times f read at the end's place and heading. pairTotalPlace t f a b h g is the pair
 total of pass 63 with one change: two ways meet when they end at the same place, whatever their headings.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The four headings counted round to the left from east. -/
def headingIndex : Dir4 → ℕ
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 3

/-- How many quarter turns to the left carry the heading `s` to the heading `e`. -/
def lineIndex (s e : Dir4) : ℕ := (headingIndex e + 4 - headingIndex s) % 4

/-- The four lines of numbers, an eighth of a turn apart: line 0 holds the numbers with no second part,
line 1 those with equal parts, line 2 those with no first part, line 3 those with opposite parts. -/
def OnLine (k : ℕ) (z : ℤ × ℤ) : Prop :=
  if k = 0 then z.2 = 0 else if k = 1 then z.1 = z.2 else if k = 2 then z.1 = 0 else z.1 = -z.2

/-- The total over the ways of `t` records from `a` with heading `d`, of the way's number times a
quantity read at the end's place and heading. -/
def turnTotalH : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → Dir4 → ℤ × ℤ
  | 0, f, a, d => (f a d, 0)
  | t + 1, f, a, d =>
    sum3 (fun m => gmul (turnTotalH t f (stepTo a (moveDir m d)) (moveDir m d)) (moveNum m))

/-- The pair total when two ways meet at the same place whatever their headings. -/
def pairTotalPlace : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → ℤ × ℤ → Dir4 → Dir4 → ℤ × ℤ
  | 0, f, a, b, _, _ => if a = b then (f a, 0) else (0, 0)
  | t + 1, f, a, b, h, g =>
    sum3 (fun m => sum3 (fun n =>
      gmul (gmul (gconj (moveNum m)) (moveNum n))
        (pairTotalPlace t f (stepTo a (moveDir m h)) (stepTo b (moveDir n g)) (moveDir m h) (moveDir n g))))

end APFPaper6.TurnRule
