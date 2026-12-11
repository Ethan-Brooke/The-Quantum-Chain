/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TurnRule
title: Data for the rule by which ways on a square grid cancel: the number of a way as a pair of whole numbers, the product of two such numbers, the table that carries the numbers at the four headings through one record when a corner multiplies by a given number, and the total of a quantity over all the ways of a given length under the eighth-turn rule
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 06:46 HST (08:46 by his clock): "get the canceling rule". The author's ruling
 of 2026-11-19 05:17 HST as recorded by the other seat
 (RULING_a_way_taken_once_fully_round_counts_as_its_reverse_where_two_ways_meet_2026-11-19): "Where two
 ways meet, a way that has carried what is held once fully round counts as the reverse of the same way
 that has not"; standing there: a named reading of the K layer, not an input; scope: two ways with the
 same ends that keep no record. The other seat's whole-number arithmetic of ways, read as memos and not
 imported: a collection of ways has two parts and a weight, the sum of their squares (pass 137); "One
 eighth on among ways is a quarter turn of the profile, doubled"; "Four holds bring the profile back and
 carry the ways to their reverse" (pass 140); two ways with the same ends differ by a round trip (pass
 135). Def_APFPaper6_SignedWays (pass 59: a stand-in rule, not derived).
standing: SUPPLIED. Bare data. It meets no declared form. The one reading this seat adds, and nothing on
 file gives: on a grid, what a way holds between records includes its heading, so a corner of the way is
 a quarter turn of what it holds.
statement: gmul is the product of two pairs taken as numbers of ways (first parts multiplied less second
 parts multiplied; the two cross products added). Headings holds a number at each of the four headings.
 tableStep w x carries x through one record: at each heading, the number already at that heading, plus w
 times the number at the heading a left corner comes from, plus the mirror of w times the number at the
 heading a right corner comes from; nothing from the heading behind. twoPlusThree y x is twice y and
 three times x. turnTotal t f a h is the total, over every way of t records from the place a with heading
 h, of the way's number times f at its end, where going straight on multiplies the number by one, a left
 corner by (1, 1), a right corner by (1, -1), and no way turns straight back.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The product of two numbers of ways. -/
def gmul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- A number at each of the four headings. -/
@[ext] structure Headings where
  east : ℤ × ℤ
  north : ℤ × ℤ
  west : ℤ × ℤ
  south : ℤ × ℤ

/-- One record of the turn table, when a left corner multiplies by `w` and a right corner by its mirror. -/
def tableStep (w : ℤ × ℤ) (x : Headings) : Headings where
  east := (x.east.1 + (gmul w x.south).1 + (gmul (w.1, -w.2) x.north).1,
    x.east.2 + (gmul w x.south).2 + (gmul (w.1, -w.2) x.north).2)
  north := (x.north.1 + (gmul w x.east).1 + (gmul (w.1, -w.2) x.west).1,
    x.north.2 + (gmul w x.east).2 + (gmul (w.1, -w.2) x.west).2)
  west := (x.west.1 + (gmul w x.north).1 + (gmul (w.1, -w.2) x.south).1,
    x.west.2 + (gmul w x.north).2 + (gmul (w.1, -w.2) x.south).2)
  south := (x.south.1 + (gmul w x.west).1 + (gmul (w.1, -w.2) x.east).1,
    x.south.2 + (gmul w x.west).2 + (gmul (w.1, -w.2) x.east).2)

/-- Twice `y` and three times `x`. -/
def twoPlusThree (y x : ℤ × ℤ) : ℤ × ℤ := (2 * y.1 + 3 * x.1, 2 * y.2 + 3 * x.2)

/-- The total over the ways of `t` records from `a` with heading `h`, under the eighth-turn rule. -/
def turnTotal : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, f, a, _ => (f a, 0)
  | t + 1, f, a, h =>
    ((turnTotal t f (a.1 + h.1, a.2 + h.2) h).1 +
        ((turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).1 -
          (turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).2) +
        ((turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).1 +
          (turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).2),
      (turnTotal t f (a.1 + h.1, a.2 + h.2) h).2 +
        ((turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).1 +
          (turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).2) +
        ((turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).2 -
          (turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).1))

end APFPaper6.TurnRule
