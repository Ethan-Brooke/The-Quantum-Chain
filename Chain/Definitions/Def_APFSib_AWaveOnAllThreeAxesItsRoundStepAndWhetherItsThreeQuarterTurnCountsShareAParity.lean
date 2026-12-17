/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-16; not gated, not reviewed)
name: APFSib_AWaveOnAllThreeAxesItsRoundStepAndWhetherItsThreeQuarterTurnCountsShareAParity
title: A wave on all three axes, its round step, and whether its three quarter-turn counts share a parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 06:24 Pacific: "drives each ring there isn't derived. - derive it" (of Sib 516's
 open point: what drives each ring when the field is not still).
status: SUPPLIED (definitions only).
statement: phaseAt m p: m.x p.x + m.y p.y + m.z p.z, the quarter turns a wave of counts m has at place p. wave3 m q: the
 number q turned phaseAt m p quarter turns at each place p (the tree's turns; a wave along one axis is row 484's
 wave). coordOf k m: the count along axis k. roundStep m q: the step a round of ticks (second axis, third, first;
 row 1641's roundTicks) takes a wave's number to, three of row 484's waveStep. sameParity m: whether the three
 counts are all even or all odd. twoRoundTurn m: 1 where they share a parity, 3 where they do not. unitNum j: the
 four unit numbers, one part of one heading at a time.
note: These name pieces of the tree's own fields and ticks. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_SibsGridMotionABoxOfReachTheBackTickTheFieldCarriedRoundAWaveAlongAnAxisItsStepAndWhatAPlaceSendsAheadAndBehind

set_option autoImplicit false

namespace APFSib.MovingDrive

open APFPaper6.TurnRule3 APFOne.GridMotion

/-- The quarter turns a wave of counts `m` has at place `p`. -/
def phaseAt (m p : V3) : ℤ := m.x * p.x + m.y * p.y + m.z * p.z

/-- A wave on all three axes: `q` turned `phaseAt m p` quarter turns at each place `p`. -/
def wave3 (m : V3) (q : Num4) : V3 → Num4 := fun p => turns (phaseAt m p) q

/-- The count along axis `k`. -/
def coordOf : Fin 3 → V3 → ℤ
  | ⟨0, _⟩, m => m.x
  | ⟨1, _⟩, m => m.y
  | ⟨2, _⟩, m => m.z

/-- The step a round of ticks (second axis, third, first) takes a wave's number to. -/
def roundStep (m : V3) (q : Num4) : Num4 := waveStep m.x (waveStep m.z (waveStep m.y q))

/-- Whether the three counts are all even or all odd. -/
def sameParity (m : V3) : Bool := m.x % 2 == m.y % 2 && m.y % 2 == m.z % 2

/-- The quarter turns two rounds give: one where the counts share a parity, three where they do not. -/
def twoRoundTurn (m : V3) : ℤ := cond (sameParity m) 1 3

/-- The four unit numbers. -/
def unitNum : Fin 4 → Num4 := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

end APFSib.MovingDrive
