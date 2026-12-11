/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 317, 2026-11-30; not gated, not reviewed)
name: APFOne_ThePlanesPotentialLogOfTheSquaredDistanceLessTwelveOverItAveragedOverARoundsPendingStepsAndTheQuarterWordsMovesFromContextTwo
title: The plane's potential, the log of the squared distance less twelve over it; averaged over a round's pending
 steps; the quarter word's moves from context two; and the disc
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 17:57 Pacific: "proceed". This seat's plan for the walk home (NOTE of
 15:57), step W3: log|x|² - c/|x|² kept on average over each round of three steps, here with c = 12. Pass 297's
 qwBranch table; this seat's pass 315 (holdPol 0: the quarter word at context 2, the x-reading at contexts 0 and 1).
status: DEFINITIONS.
statement: in words.
 1. (hgap) u - u²/2 + u³/3 - log(1 + u), the gap of the cubic over the log.
 2. (G2) The potential at (y1, y2): log(y1² + y2²) - 12/(y1² + y2²).
 3. (qw, dy, dz, sg) The quarter word's weights (a twenty-fourth for a success, a forty-eighth for a miss); its move
    on the second and third axes from context 2 (a success's table move, a miss none); and a sign.
 4. (potAt c) The potential averaged over what is left of the round at context c: at context 2 itself; at context 1
    over the third axis's two steps; at context 0 over the four steps of the second and third axes.
 5. (roundPot P1 P2 x) The larger of nought and potAt at x's context, at x's second and third coordinates less P1, P2.
 6. (inDisc P1 P2 x) Whether x's second and third coordinates are less than ten from (P1, P2): their squares' sum under 100.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWalkOnStatesItsExpectationStoppedWhereAConditionHoldsAndANumbersWalkInTheOneWorldTakingTheQuarterWordWhereAChoiceSaysAndTheXReadingElsewhere
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.WorldInst APFOne.QuarterRaw

namespace APFOne.Plane

/-- 1. The gap of the cubic over the log. -/
noncomputable def hgap (u : ℝ) : ℝ := u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u)

/-- 2. The potential on the plane: the log of the squared distance, less twelve over it. -/
noncomputable def G2 (y1 y2 : ℝ) : ℝ := Real.log (y1 ^ 2 + y2 ^ 2) - 12 / (y1 ^ 2 + y2 ^ 2)

/-- 3. The quarter word's weights and its moves on the second and third axes from context 2; a sign. -/
noncomputable def qw (j : Fin 32) : ℝ := if j.val < 16 then 1 / 24 else 1 / 48
def dy (j : Fin 32) : ℝ := if j.val < 16 then ((qwBranch 2 j).2.2.1.y : ℝ) else 0
def dz (j : Fin 32) : ℝ := if j.val < 16 then ((qwBranch 2 j).2.2.1.z : ℝ) else 0
def sg (t : Fin 2) : ℝ := if t = 0 then 1 else -1

/-- 4. The potential averaged over what is left of the round at context `c`. -/
noncomputable def potAt (c : Fin 3) (d1 d2 : ℝ) : ℝ :=
  if c = 2 then G2 d1 d2 else if c = 1 then (G2 d1 (d2 + 1) + G2 d1 (d2 - 1)) / 2
  else (G2 (d1 + 1) (d2 + 1) + G2 (d1 + 1) (d2 - 1) + G2 (d1 - 1) (d2 + 1) + G2 (d1 - 1) (d2 - 1)) / 4

/-- 5. The round's potential at a situation, and 6. the disc. -/
noncomputable def roundPot (P1 P2 : ℤ) (x : Sit) : ℝ :=
  max 0 (potAt x.2.1 ((x.2.2.y - P1 : ℤ) : ℝ) ((x.2.2.z - P2 : ℤ) : ℝ))

def inDisc (P1 P2 : ℤ) (x : Sit) : Bool := decide ((x.2.2.y - P1) ^ 2 + (x.2.2.z - P2) ^ 2 < 100)

end APFOne.Plane
