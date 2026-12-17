/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_UndoingATickThroughLinksTheWalkBackAFrameAtEachPlaceAndTwoAxesExchanged
title: Undoing a tick through links: the relay's walk back, the step walked back, a frame at each place, ticks
 along a list of axes and walked back, and a field with its first two axes exchanged
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:05 Pacific, "dig in on the time reversal stuff... we have a reading of
 time that could help here". The reading: the author's words of 2026-11-28 20:33 Pacific, "Time reversal is
 undoing whatever information just landed", ruled with call 62 as corrected (the mirror is conjugation with every
 link turned over, and it keeps time running forward; time reversal is the undoing of a word). The tick through
 links is Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace (tickThrough); the tube form is tubeFormLinks.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. relayBack q: the relay's walk back on one number (its adjoint read as two complex numbers).
 2. swapParts q: a number with its two parts exchanged.
 3. frame q: the parts exchanged, the part with the axis first turned by the unit.
 4. halfFrame q: the part with the axis turned by the unit, the part against it left.
 5. atEach f psi: the map f at every place.
 6. stepThrough k lnk psi: a tick's step through links without its relay: the part with the axis from the place
    behind, the part against it from the place ahead, each turned by the link it crosses.
 7. stepBack k lnk psi: that step walked back.
 8. tickBack k lnk psi: a tick walked back: the step walked back, then the relay's walk back at every place.
 9. runTicks L ks psi: ticks along the axes of the list ks, the head first, each through its axis's links.
 10. walkBack L ks psi: those ticks walked back, the last first.
 11. twice q: twice a number.
 12. swapV p, swapAxis k, swapL L, swapF psi: a place with its first two coordinates exchanged; the first two axes
     exchanged; links read with both exchanged; a field read at exchanged places.
 13. negTube: the tube form turned over. tubeTurn p: the turn at p by the product of the halves (rounded down) of
     one plus each of its first two coordinates.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

/-- 1. The relay's walk back on one number. -/
def relayBack (q : Num4) : Num4 := ⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩

/-- 2. A number with its two parts exchanged. -/
def swapParts (q : Num4) : Num4 := ⟨q.y, q.z, q.r, q.x⟩

/-- 3. The frame: the parts exchanged, the part with the axis first turned by the unit. -/
def frame (q : Num4) : Num4 := ⟨q.y, q.z, -q.x, q.r⟩

/-- 4. The part with the axis turned by the unit, the part against it left. -/
def halfFrame (q : Num4) : Num4 := ⟨-q.x, q.r, q.y, q.z⟩

/-- 5. A map at every place. -/
def atEach (f : Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 := fun p => f (ψ p)

/-- 6. A tick's step through links, without its relay. -/
def stepThrough (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  trueFrom (iPow (lnk (behind k p)) (ψ (behind k p))) (iPow (-(lnk p)) (ψ (ahead k p)))

/-- 7. The step walked back. -/
def stepBack (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  trueFrom (iPow (-(lnk p)) (ψ (ahead k p))) (iPow (lnk (behind k p)) (ψ (behind k p)))

/-- 8. A tick walked back. -/
def tickBack (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 :=
  atEach relayBack (stepBack k lnk ψ)

/-- 9. Ticks along a list of axes, the head first. -/
def runTicks (L : Fin 3 → V3 → ZMod 4) : List (Fin 3) → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | k :: ks, ψ => runTicks L ks (tickThrough k (L k) ψ)

/-- 10. Those ticks walked back, the last first. -/
def walkBack (L : Fin 3 → V3 → ZMod 4) : List (Fin 3) → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | k :: ks, ψ => tickBack k (L k) (walkBack L ks ψ)

/-- 11. Twice a number. -/
def twice (q : Num4) : Num4 := ⟨2 * q.r, 2 * q.x, 2 * q.y, 2 * q.z⟩

/-- 12. A place with its first two coordinates exchanged. -/
def swapV (p : V3) : V3 := ⟨p.y, p.x, p.z⟩

/-- 12. The first two axes exchanged. -/
def swapAxis : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | _ => 2

/-- 12. Links read with the first two axes and coordinates exchanged. -/
def swapL (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k p => L (swapAxis k) (swapV p)

/-- 12. A field read at exchanged places. -/
def swapF (ψ : V3 → Num4) : V3 → Num4 := fun p => ψ (swapV p)

/-- 13. The tube form turned over. -/
def negTube : Fin 3 → V3 → ZMod 4 := fun k p => -(APFOne.TubeForm.tubeFormLinks k p)

/-- 13. The turn at each place that carries the tube form turned over to the tube form with two axes exchanged. -/
def tubeTurn (p : V3) : ZMod 4 := (((p.x + 1) / 2 * ((p.y + 1) / 2) : ℤ) : ZMod 4)

end APFSib.Undoing
