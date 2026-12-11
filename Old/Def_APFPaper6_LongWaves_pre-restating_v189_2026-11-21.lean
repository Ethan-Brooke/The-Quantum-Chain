/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_LongWaves
title: Data for the stripe law with two directions: patterns of numbers over the four headings scaled and laid together, the long-wave patterns and their directions, the weight, the flow, the pair number and the place number of a pattern, one record of the turn rule on a pattern at every place, and a ramp
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 10:06 HST: "Prove it in lean", to this seat's "The stripe law is still machine-run.
 Next I would try to prove it in Lean, starting with the head-on case." His ruling of 09:56 HST, recorded
 by this seat: two ways meet only when they arrive at the same place with the same heading. Def_APFPaper6_TurnRule
 (pass 60: Headings, tableStep, gmul). Def_APFPaper6_PairsOfWays (pass 63: gconj).
standing: SUPPLIED. Bare data. It meets no declared form. hpair and hweight follow the ruling of 09:56 HST:
 only numbers at the same heading are multiplied together. That what is counted is the weight (the sum
 squared) is this seat's reading and is not ruled.
statement: hscale c x multiplies each heading's number by the whole number c; hadd lays two patterns
 together. headingTimes p x multiplies each heading's number by how far one hop with that heading goes
 along p. wave a b is the pattern with (2a, 0) heading east, (a+b, a+b) north, (0, 2b) west and
 (a-b, -(a-b)) south; waveDir a b is (a squared less b squared, twice a b). hweight is the sum of the
 squares of the eight parts. hflow is the weight heading east less that heading west, and north less
 south. hpair x y adds, over the four headings, the mirror of x's number times y's. hsum adds the four
 numbers: the number at a place if headings did not count. fieldStep is one record of the turn rule on a
 pattern at every place: the table of pass 60, then one hop along the new heading. ramp a b β x is
 wave a b with strength β and eight times the reading of x along waveDir a b, and a fixed correction.
 startField is one way at the start heading east. boxSum r F adds F over the places no more than r hops
 along each axis from the start.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- A number at each heading, each multiplied by the whole number `c`. -/
def hscale (c : ℤ) (x : Headings) : Headings :=
  ⟨(c * x.east.1, c * x.east.2), (c * x.north.1, c * x.north.2), (c * x.west.1, c * x.west.2),
    (c * x.south.1, c * x.south.2)⟩

/-- Two patterns laid together: heading by heading, the numbers added. -/
def hadd (x y : Headings) : Headings :=
  ⟨(x.east.1 + y.east.1, x.east.2 + y.east.2), (x.north.1 + y.north.1, x.north.2 + y.north.2),
    (x.west.1 + y.west.1, x.west.2 + y.west.2), (x.south.1 + y.south.1, x.south.2 + y.south.2)⟩

/-- Each heading's number multiplied by how far one hop with that heading goes along `p`. -/
def headingTimes (p : ℤ × ℤ) (x : Headings) : Headings :=
  ⟨(p.1 * x.east.1, p.1 * x.east.2), (p.2 * x.north.1, p.2 * x.north.2),
    (-p.1 * x.west.1, -p.1 * x.west.2), (-p.2 * x.south.1, -p.2 * x.south.2)⟩

/-- The long-wave pattern with the two whole numbers `a` and `b`. -/
def wave (a b : ℤ) : Headings := ⟨(2 * a, 0), (a + b, a + b), (0, 2 * b), (a - b, -(a - b))⟩

/-- The direction of the pattern `wave a b`: the pair `(a, b)` multiplied by itself. -/
def waveDir (a b : ℤ) : ℤ × ℤ := (a ^ 2 - b ^ 2, 2 * a * b)

/-- The weight of a pattern: each heading's number squared, and the four added. -/
def hweight (x : Headings) : ℤ :=
  x.east.1 ^ 2 + x.east.2 ^ 2 + (x.north.1 ^ 2 + x.north.2 ^ 2) + (x.west.1 ^ 2 + x.west.2 ^ 2) +
    (x.south.1 ^ 2 + x.south.2 ^ 2)

/-- The flow of a pattern: the weight heading east less the weight heading west, and the weight heading
north less the weight heading south. -/
def hflow (x : Headings) : ℤ × ℤ :=
  (x.east.1 ^ 2 + x.east.2 ^ 2 - (x.west.1 ^ 2 + x.west.2 ^ 2),
    x.north.1 ^ 2 + x.north.2 ^ 2 - (x.south.1 ^ 2 + x.south.2 ^ 2))

/-- The pair number of two patterns when only numbers at the same heading meet: at each heading the
mirror of the first number times the second, and the four added. -/
def hpair (x y : Headings) : ℤ × ℤ :=
  ((gmul (gconj x.east) y.east).1 + (gmul (gconj x.north) y.north).1 + (gmul (gconj x.west) y.west).1 +
      (gmul (gconj x.south) y.south).1,
    (gmul (gconj x.east) y.east).2 + (gmul (gconj x.north) y.north).2 + (gmul (gconj x.west) y.west).2 +
      (gmul (gconj x.south) y.south).2)

/-- The four numbers of a pattern added: the number at a place if headings did not count. -/
def hsum (x : Headings) : ℤ × ℤ :=
  (x.east.1 + x.north.1 + x.west.1 + x.south.1, x.east.2 + x.north.2 + x.west.2 + x.south.2)

/-- One record of the turn rule on a pattern at every place: each way turns or goes straight on, and
hops along its new heading. -/
def fieldStep (ψ : ℤ × ℤ → Headings) (x : ℤ × ℤ) : Headings :=
  ⟨(tableStep (1, 1) (ψ (x.1 - 1, x.2))).east, (tableStep (1, 1) (ψ (x.1, x.2 - 1))).north,
    (tableStep (1, 1) (ψ (x.1 + 1, x.2))).west, (tableStep (1, 1) (ψ (x.1, x.2 + 1))).south⟩

/-- A ramp: the pattern `wave a b` with a strength that rises along the pattern's direction, eight for
each unit of the direction, from the level `β`, with a fixed correction. -/
def ramp (a b β : ℤ) (x : ℤ × ℤ) : Headings :=
  hadd
    (hscale (β + 8 * ((waveDir a b).1 * x.1 + (waveDir a b).2 * x.2) + 3 * (a ^ 2 + b ^ 2)) (wave a b))
    (hscale (-6) (headingTimes (waveDir a b) (wave a b)))

/-- One way at the start, heading east, with the number one. -/
def startField (x : ℤ × ℤ) : Headings :=
  if x = (0, 0) then ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩ else ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩

/-- The sum of a quantity over the places no more than `r` hops along each axis from the start. -/
def boxSum (r : ℕ) (F : ℤ × ℤ → ℤ) : ℤ :=
  ((List.range (2 * r + 1)).map
    (fun (i : ℕ) =>
      ((List.range (2 * r + 1)).map (fun (j : ℕ) => F ((i : ℤ) - (r : ℤ), (j : ℤ) - (r : ℤ)))).sum)).sum

end APFPaper6.TurnRule
