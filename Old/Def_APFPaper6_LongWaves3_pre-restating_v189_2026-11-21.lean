/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_LongWaves3
title: Data for the stripe law with three directions: patterns of numbers over the six headings scaled and laid together, the long-wave patterns and their directions, the weight, the flow, the pair number and the place number of a pattern, one record of the turn rule on a pattern at every place, and a ramp
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 10:06 HST: "Prove it in lean". His ruling of 09:56 HST (which ways meet).
 Def_APFPaper6_TurnRule3 (pass 61: Headings6, tableStep3, qmul, weight, dot). Def_APFPaper6_PairsOfWays3
 (pass 63: qconj). Def_APFPaper6_LongWaves (this pass: the same with two directions).
standing: SUPPLIED. Bare data. It meets no declared form. A way's number has four whole parts multiplied
 as quaternions are; that is this seat's choice and is not ruled. h6pair and h6weight follow the ruling of
 09:56 HST: only numbers at the same heading are multiplied together.
statement: nscale and nadd scale and add numbers with four parts; h6scale and h6add do the same heading
 by heading. headingTimes3 p x multiplies each heading's number by how far one hop with that heading
 goes along p. wave3 a b c d is the long-wave pattern written out at the six headings; waveDir3 a b c d
 is its direction: a squared and b squared less c squared less d squared; twice (b c less a d); minus
 twice (a c and b d). h6weight adds the weights of the six numbers. h6flow is, along each direction, the
 weight heading that way less the weight heading the other way. h6pair x y adds, over the six headings,
 the mirror of x's number times y's. h6sum adds the six numbers: the number at a place if headings did
 not count. fieldStep3 is one record of the turn rule on a pattern at every place: the table of pass 61,
 then one hop along the new heading. ramp3 a b c d β x is wave3 a b c d with strength β and eighteen
 times the reading of x along the direction, and a fixed correction.
-/
import Definitions.Def_APFPaper6_PairsOfWays3
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- A number with four parts multiplied by the whole number `c`. -/
def nscale (c : ℤ) (q : Num4) : Num4 := ⟨c * q.r, c * q.x, c * q.y, c * q.z⟩

/-- Two numbers with four parts added. -/
def nadd (p q : Num4) : Num4 := ⟨p.r + q.r, p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- A number at each of the six headings, each multiplied by the whole number `c`. -/
def h6scale (c : ℤ) (x : Headings6) : Headings6 :=
  ⟨nscale c x.px, nscale c x.mx, nscale c x.py, nscale c x.my, nscale c x.pz, nscale c x.mz⟩

/-- Two patterns laid together: heading by heading, the numbers added. -/
def h6add (x y : Headings6) : Headings6 :=
  ⟨nadd x.px y.px, nadd x.mx y.mx, nadd x.py y.py, nadd x.my y.my, nadd x.pz y.pz, nadd x.mz y.mz⟩

/-- Each heading's number multiplied by how far one hop with that heading goes along `p`. -/
def headingTimes3 (p : V3) (x : Headings6) : Headings6 :=
  ⟨nscale p.x x.px, nscale (-p.x) x.mx, nscale p.y x.py, nscale (-p.y) x.my, nscale p.z x.pz,
    nscale (-p.z) x.mz⟩

/-- The long-wave pattern with the four whole numbers `a`, `b`, `c`, `d`. -/
def wave3 (a b c d : ℤ) : Headings6 :=
  ⟨⟨2 * a, 2 * b, 0, 0⟩, ⟨0, 0, 2 * c, -(2 * d)⟩, ⟨a - d, b + c, b + c, a - d⟩,
    ⟨a + d, b - c, -(b - c), -(a + d)⟩, ⟨a - c, b - d, -(a - c), b - d⟩,
    ⟨a + c, b + d, a + c, -(b + d)⟩⟩

/-- The direction of the pattern `wave3 a b c d`. -/
def waveDir3 (a b c d : ℤ) : V3 :=
  ⟨a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), -(2 * (a * c + b * d))⟩

/-- The weight of a pattern: the weights of its six numbers added. -/
def h6weight (x : Headings6) : ℤ :=
  weight x.px + weight x.mx + weight x.py + weight x.my + weight x.pz + weight x.mz

/-- The flow of a pattern: along each of the three directions, the weight heading that way less the
weight heading the other way. -/
def h6flow (x : Headings6) : V3 :=
  ⟨weight x.px - weight x.mx, weight x.py - weight x.my, weight x.pz - weight x.mz⟩

/-- The pair number of two patterns when only numbers at the same heading meet: at each heading the
mirror of the first number times the second, and the six added. -/
def h6pair (x y : Headings6) : Num4 :=
  nadd
    (nadd (nadd (qmul (qconj x.px) y.px) (qmul (qconj x.mx) y.mx))
      (nadd (qmul (qconj x.py) y.py) (qmul (qconj x.my) y.my)))
    (nadd (qmul (qconj x.pz) y.pz) (qmul (qconj x.mz) y.mz))

/-- The six numbers of a pattern added: the number at a place if headings did not count. -/
def h6sum (x : Headings6) : Num4 :=
  nadd (nadd (nadd x.px x.mx) (nadd x.py x.my)) (nadd x.pz x.mz)

/-- One record of the turn rule on a pattern at every place: each way turns or goes straight on, and
hops along its new heading. -/
def fieldStep3 (ψ : V3 → Headings6) (x : V3) : Headings6 :=
  ⟨(tableStep3 (ψ ⟨x.x - 1, x.y, x.z⟩)).px, (tableStep3 (ψ ⟨x.x + 1, x.y, x.z⟩)).mx,
    (tableStep3 (ψ ⟨x.x, x.y - 1, x.z⟩)).py, (tableStep3 (ψ ⟨x.x, x.y + 1, x.z⟩)).my,
    (tableStep3 (ψ ⟨x.x, x.y, x.z - 1⟩)).pz, (tableStep3 (ψ ⟨x.x, x.y, x.z + 1⟩)).mz⟩

/-- A ramp: the pattern `wave3 a b c d` with a strength that rises along the pattern's direction,
eighteen for each unit of the direction, from the level `β`, with a fixed correction. -/
def ramp3 (a b c d β : ℤ) (x : V3) : Headings6 :=
  h6add
    (h6scale (β + 18 * dot (waveDir3 a b c d) x + 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) (wave3 a b c d))
    (h6scale (-15) (headingTimes3 (waveDir3 a b c d) (wave3 a b c d)))

end APFPaper6.TurnRule3
