/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
title: The grid's tick for one way read through a link on each step along an axis, a local turn by the grid's own unit at each place with the turn of the links that goes with it, and the tick with any maps on what crosses a step
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: builder MSG_054 (2026-11-27 06:51 Pacific) and the note of pass 234: section 2 (whether a tick
 through links can carry the side exchange) and call 33, choice (c) (a sign turn with the tick reading
 signed links). Built on MarkGrid.tickField, MarkWorld.relay and turnInPlace as they stand.
status: SUPPLIED definitions on the grid's own tick. Nothing is derived from the inputs.
statement: in words.
 1. iTurn: a way's number turned in place by the unit ⟨0, 1, 0, 0⟩, by which the one world turns.
 2. iPow n: iTurn taken n times, for n a count of quarter turns read modulo four.
 3. trueFrom a b: the number whose part on the heading with the axis is a's and whose part on the heading
    against it is b's.
 4. tickThrough k lnk ψ: the tick of one way along axis k, where what arrives at a place from the place
    behind is turned by the link of the step from there, and what arrives from the place ahead is turned
    back by the link of the step to there.
 5. turnAtEach g ψ: the field turned at each place p by g p quarter turns.
 6. turnLinks k g lnk: the links that go with it: the step from p to the place ahead gets
    lnk p + g (ahead p) - g p.
 7. tickThroughMaps k fwd bwd ψ: the tick with any maps on what crosses a step: fwd p on what arrives at p
    from behind, bwd p on what arrives from ahead.
 8. KeepsNoughtWith f and KeepsNoughtAgainst f: a map on what crosses a step that leaves the part on the
    heading (with, or against, the axis) nought exactly when it was nought.
 9. ExchangesSides σ: a map of a way's number whose part on the heading with the axis is nought exactly when
    the part against it was, and the other way round.
 10. exchangeAt σ p0 ψ: the field with σ applied at p0 only.
 11. On the grid of two ways (TwoWaysGrid.JField): tickSecondThrough and tickFirstThrough, each way's tick
    read through links, laid out as TwoWaysGrid.tickSecond and TwoWaysGrid.tickFirst are; and
    turnSecondAtEach and turnFirstAtEach, each way turned at each of its places by g quarter turns.
 12. jointPow n J: a joint with both of its numbers turned by n quarter turns; turnJointAt n Ψ: the joint at
    each pair of places (p, q) so turned by n p q.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFSib.Links

open APFPaper6.TurnRule3

/-- 1. A way's number turned in place by the unit ⟨0, 1, 0, 0⟩. -/
def iTurn (q : Num4) : Num4 := turnInPlace ⟨0, 1, 0, 0⟩ q

/-- 2. `iTurn` taken `n` times, `n` read modulo four. -/
def iPow (n : ZMod 4) : Num4 → Num4 := iTurn^[n.val]

/-- 3. The part with the axis from `a`, the part against it from `b`. -/
def trueFrom (a b : Num4) : Num4 := ⟨a.r, a.x, b.y, b.z⟩

/-- 4. The tick of one way along axis `k`, read through a link on each step. -/
def tickThrough (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  trueFrom (iPow (lnk (APFPaper6.MarkGrid.behind k p))
      (APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.behind k p))))
    (iPow (-(lnk p)) (APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.ahead k p))))

/-- 5. The field turned at each place `p` by `g p` quarter turns. -/
def turnAtEach (g : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p => iPow (g p) (ψ p)

/-- 6. The links that go with a turn at each place. -/
def turnLinks (k : Fin 3) (g : V3 → ZMod 4) (lnk : V3 → ZMod 4) : V3 → ZMod 4 := fun p =>
  lnk p + g (APFPaper6.MarkGrid.ahead k p) - g p

/-- 7. The tick with any maps on what crosses a step. -/
def tickThroughMaps (k : Fin 3) (fwd bwd : V3 → Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  trueFrom (fwd p (APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.behind k p))))
    (bwd p (APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.ahead k p))))

/-- 8. A map that leaves the part with the axis nought exactly when it was nought. -/
def KeepsNoughtWith (f : Num4 → Num4) : Prop :=
  ∀ q : Num4, ((f q).r = 0 ∧ (f q).x = 0) ↔ (q.r = 0 ∧ q.x = 0)

/-- 8. A map that leaves the part against the axis nought exactly when it was nought. -/
def KeepsNoughtAgainst (f : Num4 → Num4) : Prop :=
  ∀ q : Num4, ((f q).y = 0 ∧ (f q).z = 0) ↔ (q.y = 0 ∧ q.z = 0)

/-- 9. A map that exchanges the two parts' being nought. -/
def ExchangesSides (σ : Num4 → Num4) : Prop :=
  ∀ q : Num4, (((σ q).r = 0 ∧ (σ q).x = 0) ↔ (q.y = 0 ∧ q.z = 0)) ∧
    (((σ q).y = 0 ∧ (σ q).z = 0) ↔ (q.r = 0 ∧ q.x = 0))

/-- 10. The field with `σ` applied at `p0` only. -/
def exchangeAt (σ : Num4 → Num4) (p0 : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  if p = p0 then σ (ψ p) else ψ p

/-- 11. The second way's tick, read through links. -/
def tickSecondThrough (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.JField := fun p q =>
  (tickThrough k lnk (fun q' => (Ψ p q').1) q, tickThrough k lnk (fun q' => (Ψ p q').2) q)

/-- 11. The first way's tick, read through links. -/
def tickFirstThrough (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.JField := fun p q =>
  APFPaper6.TwoWaysGrid.swapJ
    (tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) p,
      tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) p)

/-- 11. The second way turned at each of its places `q` by `g q` quarter turns. -/
def turnSecondAtEach (g : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.JField := fun p q =>
  (iPow (g q) (Ψ p q).1, iPow (g q) (Ψ p q).2)

/-- 11. The first way turned at each of its places `p` by `g p` quarter turns. -/
def turnFirstAtEach (g : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.JField := fun p q =>
  APFPaper6.TwoWaysGrid.swapJ
    (iPow (g p) (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1,
      iPow (g p) (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2)

/-- 12. A joint with both of its numbers turned by `n` quarter turns. -/
def jointPow (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  (iPow n J.1, iPow n J.2)

/-- 12. The joint at each pair of places turned by its own count. -/
def turnJointAt (n : V3 → V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.JField := fun p q => jointPow (n p q) (Ψ p q)

end APFSib.Links
