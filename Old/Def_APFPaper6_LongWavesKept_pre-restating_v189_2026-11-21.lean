/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_LongWavesKept
title: Data for long waves under the kept rule with two directions: a pattern multiplied by one number, a pattern relabelled heading by heading, one record of the kept rule on a pattern at every place, and a ramp of a relabelled long-wave pattern
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 11:41 HST (13:41 by his clock): "dig in here as proposed", after his ruling
 of 11:32 HST (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19).
 Def_APFPaper6_TheKeptRule (pass 67); Def_APFPaper6_LongWaves (pass 65), whose patterns are used.
standing: SUPPLIED. Bare data. It meets no declared form. The definitions of pass 65 are not changed.
statement: gscaleH z x is the pattern x with the number at every heading multiplied by the number z.
 relabel x is x with the number at each heading turned by as many quarter turns as the heading is left
 corners on from east: east as it is, north a quarter turn, west a half turn, south three quarters.
 waveK a b is the long-wave pattern wave a b of pass 65, relabelled. fieldStepK is one record of the kept
 rule on a pattern at every place: the kept table, then a hop along the new heading. rampK a b β is the
 pattern wave a b with a strength that rises along the pattern's direction, four for each unit of the
 direction, from the level β, with a correction of (-2, -1) times each heading's number times its hop
 along the direction, the whole relabelled.
-/
import Definitions.Def_APFPaper6_TheKeptRule
import Definitions.Def_APFPaper6_LongWaves

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- A pattern with the number at every heading multiplied by the number `z`. -/
def gscaleH (z : ℤ × ℤ) (x : Headings) : Headings :=
  ⟨gmul z x.east, gmul z x.north, gmul z x.west, gmul z x.south⟩

/-- A pattern relabelled: the number at each heading turned by as many quarter turns as the heading is
left corners on from east. -/
def relabel (x : Headings) : Headings :=
  ⟨x.east, gmul (0, 1) x.north, gmul (-1, 0) x.west, gmul (0, -1) x.south⟩

/-- The long-wave pattern of pass 65, relabelled. -/
def waveK (a b : ℤ) : Headings := relabel (wave a b)

/-- One record of the kept rule on a pattern at every place. -/
def fieldStepK (ψ : ℤ × ℤ → Headings) (x : ℤ × ℤ) : Headings :=
  ⟨(tableStepK (ψ (x.1 - 1, x.2))).east, (tableStepK (ψ (x.1, x.2 - 1))).north,
    (tableStepK (ψ (x.1 + 1, x.2))).west, (tableStepK (ψ (x.1, x.2 + 1))).south⟩

/-- A ramp for the kept rule: `wave a b` with a strength that rises along its direction, relabelled. -/
def rampK (a b β : ℤ) (x : ℤ × ℤ) : Headings :=
  relabel (hadd
    (hscale (β + 4 * ((waveDir a b).1 * x.1 + (waveDir a b).2 * x.2)) (wave a b))
    (gscaleH (-2, -1) (headingTimes (waveDir a b) (wave a b))))

end APFPaper6.TurnRule
