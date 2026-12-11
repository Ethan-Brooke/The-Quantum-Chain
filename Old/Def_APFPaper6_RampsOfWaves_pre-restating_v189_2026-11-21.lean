/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_RampsOfWaves
title: Data for the stripe law for ramps: the level of a ramp at a place and the fixed correction it carries, with two and with three directions, and the product of two directions with two parts
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 10:22 HST: "Get the missing piece into lean", the piece being this seat's "a wave of
 a set length". Def_APFPaper6_LongWaves and Def_APFPaper6_LongWaves3 (pass 65), whose ramp and ramp3 these
 take apart.
standing: SUPPLIED. Bare data. It meets no declared form. A ramp is a wave taken to the first order in hops
 for each wave length; a wave of a set length with its full rise and fall is not written in whole numbers
 and is not defined here.
statement: rampLevel a b β x is the strength of the ramp of wave a b at the place x: β and eight times the
 reading of x along the wave's direction. rampCorr a b is the fixed correction that ramp carries. dot2 is
 the product of two directions with two parts. rampLevel3 and rampCorr3 are the same with three
 directions, with eighteen in place of eight.
-/
import Definitions.Def_APFPaper6_LongWaves
import Definitions.Def_APFPaper6_LongWaves3

set_option autoImplicit false

namespace APFPaper6.TurnRule

/-- The level of the ramp of `wave a b` at the place `x`: its strength there. -/
def rampLevel (a b β : ℤ) (x : ℤ × ℤ) : ℤ :=
  β + 8 * ((waveDir a b).1 * x.1 + (waveDir a b).2 * x.2)

/-- The fixed correction a ramp of `wave a b` carries. -/
def rampCorr (a b : ℤ) : Headings :=
  hadd (hscale (3 * (a ^ 2 + b ^ 2)) (wave a b)) (hscale (-6) (headingTimes (waveDir a b) (wave a b)))

/-- The product of two directions with two parts. -/
def dot2 (p q : ℤ × ℤ) : ℤ := p.1 * q.1 + p.2 * q.2

end APFPaper6.TurnRule

namespace APFPaper6.TurnRule3

/-- The level of the ramp of `wave3 a b c d` at the place `x`: its strength there. -/
def rampLevel3 (a b c d β : ℤ) (x : V3) : ℤ := β + 18 * dot (waveDir3 a b c d) x

/-- The fixed correction a ramp of `wave3 a b c d` carries. -/
def rampCorr3 (a b c d : ℤ) : Headings6 :=
  h6add (h6scale (5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) (wave3 a b c d))
    (h6scale (-15) (headingTimes3 (waveDir3 a b c d) (wave3 a b c d)))

end APFPaper6.TurnRule3
