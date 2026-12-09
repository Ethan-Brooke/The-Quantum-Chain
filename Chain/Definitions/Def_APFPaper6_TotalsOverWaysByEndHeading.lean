/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TotalsOverWaysByEndHeading
title: Data for the kept rule on the grid: the total over the ways of a given number of records from a place and heading, each way's number times a whole number set by the place and the heading where it ends; and the line a number lies on, by the quarter turns from the heading a way starts with to the heading it ends with
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TheKeptRule (pass 67), whose numbers for the three moves are used;
 Def_APFPaper6_PairsOfWays (pass 63), whose moves, headings, hop and total over ways (turnTotalD) this
 follows. The author, 2026-11-20 14:28 HST: "Yes - all should be derivable".
standing: SUPPLIED. Bare data. It meets no declared form. No earlier definition is changed or removed.
statement: wayTotalK t f a d is the total, over every way of t records that starts at the place a with
 the heading d, of the way's number under the kept rule times f at the place and heading where the way
 ends. It is turnTotalD of pass 63 with the kept rule's numbers and with f allowed to look at the end
 heading as well as the end place, so that the ways that end at one place with one heading can be
 picked out: by his ruling of 2026-11-19 09:56 HST those are the ways that meet.
 onLine d g z says the number z lies on the line that goes with the quarter turns, to the left, from
 the heading d to the heading g: none, the second part is nothing; one, the two parts are equal; two,
 the first part is nothing; three, the two parts are opposite.
-/
import Definitions.Def_APFPaper6_TheKeptRule

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The total over the ways of `t` records from `a` with heading `d`, under the kept rule: each
way's number times `f` at the place and the heading where it ends. -/
def wayTotalK : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → Dir4 → ℤ × ℤ
  | 0, f, a, d => (f a d, 0)
  | t + 1, f, a, d =>
    sum3 (fun m => gmul (wayTotalK t f (stepTo a (moveDir m d)) (moveDir m d)) (moveNumK m))

/-- The line a number lies on, by the quarter turns to the left from the first heading to the
second: none, one, two or three. -/
def onLine : Dir4 → Dir4 → ℤ × ℤ → Prop
  | .east, .east, z => z.2 = 0
  | .east, .north, z => z.1 = z.2
  | .east, .west, z => z.1 = 0
  | .east, .south, z => z.1 + z.2 = 0
  | .north, .north, z => z.2 = 0
  | .north, .west, z => z.1 = z.2
  | .north, .south, z => z.1 = 0
  | .north, .east, z => z.1 + z.2 = 0
  | .west, .west, z => z.2 = 0
  | .west, .south, z => z.1 = z.2
  | .west, .east, z => z.1 = 0
  | .west, .north, z => z.1 + z.2 = 0
  | .south, .south, z => z.2 = 0
  | .south, .east, z => z.1 = z.2
  | .south, .north, z => z.1 = 0
  | .south, .west, z => z.1 + z.2 = 0

end APFPaper6.TurnRule
