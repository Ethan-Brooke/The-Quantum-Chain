/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_TheEchoBrokenASeedAtTheOriginTheTubeFormWithOneLinkNudgedByAQuarterTurnAndTheCountAroundASquare
title: The echo broken: a seed at the origin, the tube form with one link nudged by a quarter turn, and the count
 of links around a square
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:48 Pacific (quoted in this packet's local-reversal definition file): the
 reflection is local and breaks down when other continuation profiles interfere with it; and 14:25: "yes", to
 type a witness that links which differ from the tube form near a run spoil its echo.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. seedAtOrigin: the unit ⟨1, 0, 0, 0⟩ at the origin, nought at every other place.
 2. nudgedTube k0 c: the tube form with one extra quarter turn on the one link along the axis k0 at the place c
    (the link from c to the next place along k0); every other link is the tube form's.
 3. squareCount L j k p: the count of the links L around the square at p spanned by the axes j and k: along j
    from p, then along k, then back along j, then back along k.
note: The nudge stands in for another object's links near a run: the least change of the tube form that is no
 change of frame (it turns the squares at its link). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_LocalReversalABallOfPlacesAFieldHeldInItLinksAgreeingInItRoundsOfTheGridAndTheReversalMaps

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. The unit at the origin, nought elsewhere. -/
def seedAtOrigin (p : V3) : Num4 :=
  if p.x = 0 ∧ p.y = 0 ∧ p.z = 0 then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩

/-- 2. The tube form with one extra quarter turn on the link along `k0` at `c`. -/
def nudgedTube (k0 : Fin 3) (c : V3) : Fin 3 → V3 → ZMod 4 := fun k p =>
  APFOne.TubeForm.tubeFormLinks k p + if k = k0 ∧ p.x = c.x ∧ p.y = c.y ∧ p.z = c.z then 1 else 0

/-- 3. The count of the links around the square at `p` spanned by the axes `j` and `k`. -/
def squareCount (L : Fin 3 → V3 → ZMod 4) (j k : Fin 3) (p : V3) : ZMod 4 :=
  L j p + L k (ahead j p) - L j (ahead k p) - L k p

end APFSib.Undoing
