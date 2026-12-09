/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces
title: The loop count of a way's links, the count of quarter turns around the square of places with a corner at a place and sides along two axes; and, for the test of whether a loop count is seen, a joint at one place, one link of a given count, five ticks of the first way, and the word of those ticks and a making
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:03 Pacific: "Proceed", to the loop count (note of pass 237, section 2).
 Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks.
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. loopCount L k k' q: the link from q along k, plus the link from there along k', less the link from the
    place one along k' from q along k, less the link from q along k'.
 2. witnessField: the joint with the first way at the origin on the heading with its axis, part z one, and
    the second way at the origin; nought everywhere else.
 3. witnessLinks n: the first way's links with the one on the step from the origin along the second axis of
    count n, and every other of count nought.
 4. fiveTicks L: the first way's tick through its links five times, along the axes in the order the
    contexts give from the first: the second, the third, the first, the second, the third.
 5. witnessWord b: in the context of the grid's first context and the marks' context b, those five ticks and
    then a making by the first way at the place one along the first axis from the origin, on the side with
    its axis.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Quarter

/-- 1. The count of quarter turns around a square of places. -/
def loopCount (L : LinksQ) (k k' : Fin 3) (q : V3) : ZMod 4 :=
  L k q + L k' (APFPaper6.MarkGrid.ahead k q) - L k (APFPaper6.MarkGrid.ahead k' q) - L k' q

/-- 2. A joint at the origin. -/
def witnessField : APFPaper6.TwoWaysGrid.JField := fun a b =>
  if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then ((⟨0, 0, 0, 1⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))
  else APFPaper6.TwoWaysGrid.zeroJ

/-- 3. One link of count `n`, on the step from the origin along the second axis. -/
def witnessLinks (n : ZMod 4) : LinksQ := fun k q => if k = 1 ∧ q = (⟨0, 0, 0⟩ : V3) then n else 0

/-- 4. The first way's tick through its links five times. -/
def fiveTicks (L : LinksQ) (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  APFSib.Links.tickFirstThrough ((0 : Fin 3) + 1 + 1 + 1 + 1 + 1) (L ((0 : Fin 3) + 1 + 1 + 1 + 1 + 1))
    (APFSib.Links.tickFirstThrough ((0 : Fin 3) + 1 + 1 + 1 + 1) (L ((0 : Fin 3) + 1 + 1 + 1 + 1))
      (APFSib.Links.tickFirstThrough ((0 : Fin 3) + 1 + 1 + 1) (L ((0 : Fin 3) + 1 + 1 + 1))
        (APFSib.Links.tickFirstThrough ((0 : Fin 3) + 1 + 1) (L ((0 : Fin 3) + 1 + 1))
          (APFSib.Links.tickFirstThrough ((0 : Fin 3) + 1) (L ((0 : Fin 3) + 1)) Ψ))))

/-- 5. Five ticks of the first way and a making by it. -/
def witnessWord (b : APFOne.MCtx) : APFPaper1.Continuation.WordFrom APFOne.Fr ((0, 0), b) :=
  ⟨_, .cons (.grid b (.tick1 _)) (.cons (.grid b (.tick1 _)) (.cons (.grid b (.tick1 _))
    (.cons (.grid b (.tick1 _)) (.cons (.grid b (.tick1 _))
      (.cons (.grid b (.mk _ true ⟨1, 0, 0⟩ true)) (.nil _))))))⟩

end APFOne.Quarter
