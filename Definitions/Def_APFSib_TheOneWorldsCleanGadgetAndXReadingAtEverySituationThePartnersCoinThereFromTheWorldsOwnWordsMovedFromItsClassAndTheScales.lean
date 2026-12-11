/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_TheOneWorldsCleanGadgetAndXReadingAtEverySituationThePartnersCoinThereFromTheWorldsOwnWordsMovedFromItsClassAndTheScales
title: The one world's clean gadget and x-reading at every situation. The partner's coin at a place, from the world's
 own word of ticks from a unit number, moved from the coin's class to the place; the partner's next axis after that
 word; the scale one over the square root of a total weight; and the two raw instruments at a situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:49 Pacific: "Proceed". The builder's MSG_237 (12:20, renumbered):
 "S := Bool × Fin 3 × V3 … Please draw the Def". Call 68 (the partner reset to a known start) and call 69 (ii) (a
 unit number, or what the world's own words leave from one, as found). The builder's twelve irrational coins (pass
 293, row 141: from context c, 10 ticks, 8 from context 1, from a named unit number at a named place, read at the
 class place) for the gadget, and this seat's twelve quarter coins (row 148: 4 ticks from e1) for the x-reading. The
 tube form and its class of a place (APFOne.TubeForm); axesFrom (pass 290); the raw instruments (APFSib.WorldInst).
status: SUPPLIED definitions. Every operator is the world's run read; the partner's start is a choice under call 69
 (ii), from the tables of rows 141 and 148.
statement: in words.
 1. shiftOf p: p less its class place, a move with even first two coordinates.
 2. gStart c x y and gLen c: the start (place and unit number) and the length of the builder's coin word from context
    c for the class place (x, y, 0); qStart c x y: the start of this seat's quarter coin word, always from e1, four
    ticks.
 3. gClass c x y and rClass c x y: the number that word leaves at the class place; gadgetCoin c p and readCoin c p:
    the number the same word from that start moved by shiftOf p leaves at p.
 4. gAxis c and qAxis c: the partner's next axis after its coin word, one past its context then: 2, 1, 1 after the
    builder's words from contexts 0, 1, 2, and c + 2 after four ticks.
 5. scale T: one over the square root of T, as a complex number.
 6. With the second way carrying: the branch map read on the second way's two parts, the partner's place first; the
    clean gadget's and the x-reading's runs with the first way as partner (it holds the coin and makes the pair with
    the second, and its ticks are the first way's); and their raw instruments.
 7. gTotal s: twice the weight of the gadget's partner coin at s. worldGadget s and worldXread s: at s = (way,
    context, place), with the carrying way as in s.1, the clean gadget with the partner holding gadgetCoin and ticking
    along gAxis through the tube form's links, scaled by one over the square root of gTotal s, ending at s; and the
    x-reading with the partner holding readCoin, the carrier ticking along its next axis and the partner along qAxis,
    scaled by one over the square root of eight, each branch ending at the same way, the next context and the
    carrier's new place.
note: The partner starts in the carrier's context. The tick does not know which way it belongs to, so one coin word
 serves a partner of either way (pass 293's note). No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOneWorldsRawInstrumentsTheBranchMapFromTheWorldsRunsTheCleanGadgetAndTheXReadingAtAPlaceWithAPartnerHeldThere
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst

namespace APFSib.WorldJoin

/-- 1. A place less its class place. -/
def shiftOf (p : V3) : V3 := APFOne.TubeForm.vsub p (APFOne.TubeForm.classOf p)

/-- 2. The start of the builder's coin word from context c for the class place (x, y, 0) (row 141). -/
def gStart (c : Fin 3) (x y : ℤ) : V3 × Num4 :=
  if c = 0 then
    (if x = 0 then (if y = 0 then (⟨-3, 0, -3⟩, APFBridge.e1) else (⟨-3, 1, -3⟩, APFBridge.e1))
     else (if y = 0 then (⟨-2, 0, -3⟩, APFBridge.e1) else (⟨-2, 1, -3⟩, APFBridge.e1)))
  else if c = 1 then
    (if x = 0 then (if y = 0 then (⟨-1, 0, -1⟩, APFBridge.e2) else (⟨-1, 1, -1⟩, APFBridge.e1))
     else (if y = 0 then (⟨2, 0, -1⟩, APFBridge.e2) else (⟨2, 1, -1⟩, APFBridge.e1)))
  else
    (if x = 0 then (if y = 0 then (⟨0, -3, -3⟩, APFBridge.e1) else (⟨0, -2, -3⟩, APFBridge.e1))
     else (if y = 0 then (⟨1, -3, -3⟩, APFBridge.e1) else (⟨1, -2, -3⟩, APFBridge.e1)))

/-- 2. The length of the builder's coin word from context c. -/
def gLen (c : Fin 3) : ℕ := if c = 1 then 8 else 10

/-- 2. The start of this seat's quarter coin word from context c for the class place (x, y, 0) (row 148). -/
def qStart (c : Fin 3) (x y : ℤ) : V3 :=
  if c = 0 then
    (if x = 0 then (if y = 0 then ⟨-1, 0, -1⟩ else ⟨-1, 1, -1⟩) else (if y = 0 then ⟨0, 0, -1⟩ else ⟨0, 1, -1⟩))
  else if c = 1 then
    (if x = 0 then (if y = 0 then ⟨-1, -1, 0⟩ else ⟨-1, 0, 0⟩) else (if y = 0 then ⟨0, -1, 0⟩ else ⟨0, 0, 0⟩))
  else
    (if x = 0 then (if y = 0 then ⟨0, -1, -1⟩ else ⟨0, 0, -1⟩) else (if y = 0 then ⟨1, -1, -1⟩ else ⟨1, 0, -1⟩))

/-- 3. The gadget's coin at the class place (x, y, 0). -/
def gClass (c : Fin 3) (x y : ℤ) : Num4 :=
  APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c (gLen c)).map APFOne.Mirror.OneStep.tick)
    (onlyAt (gStart c x y).1 (gStart c x y).2) ⟨x, y, 0⟩

/-- 3. The x-reading's coin at the class place (x, y, 0). -/
def rClass (c : Fin 3) (x y : ℤ) : Num4 :=
  APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick) (onlyAt (qStart c x y) APFBridge.e1) ⟨x, y, 0⟩

/-- 3. The gadget's partner coin at p: the builder's coin word, moved from p's class to p. -/
def gadgetCoin (c : Fin 3) (p : V3) : Num4 :=
  APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c (gLen c)).map APFOne.Mirror.OneStep.tick)
    (onlyAt (APFOne.TubeForm.vadd (gStart c (p.x % 2) (p.y % 2)).1 (shiftOf p)) (gStart c (p.x % 2) (p.y % 2)).2) p

/-- 3. The x-reading's partner coin at p: this seat's quarter coin word, moved from p's class to p. -/
def readCoin (c : Fin 3) (p : V3) : Num4 :=
  APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick)
    (onlyAt (APFOne.TubeForm.vadd (qStart c (p.x % 2) (p.y % 2)) (shiftOf p)) APFBridge.e1) p

/-- 4. The partner's next axis after the gadget's coin word: from context 0, ten ticks leave it in context 1; from
context 1, eight leave it in 0; from context 2, ten leave it in 0. -/
def gAxis (c : Fin 3) : Fin 3 := if c = 0 then 2 else 1

/-- 4. The partner's next axis after the quarter coin word. -/
def qAxis (c : Fin 3) : Fin 3 := c + 2

/-- 5. One over the square root of T. -/
noncomputable def scale (T : ℝ) : ℂ := (((Real.sqrt T)⁻¹ : ℝ) : ℂ)

/-- 6. The branch map with the second way carrying, read on its two parts from the two unit numbers; the partner's
place comes first. -/
def branchMapSecond (run : Num4 → APFPaper6.TwoWaysGrid.JField) (qp qc : V3) (s1 : Bool) : M2 :=
  !![APFBridge.cpart true (if s1 then (run APFBridge.e1 qp qc).1 else (run APFBridge.e1 qp qc).2),
      APFBridge.cpart true (if s1 then (run APFBridge.e2 qp qc).1 else (run APFBridge.e2 qp qc).2);
    APFBridge.cpart false (if s1 then (run APFBridge.e1 qp qc).1 else (run APFBridge.e1 qp qc).2),
      APFBridge.cpart false (if s1 then (run APFBridge.e2 qp qc).1 else (run APFBridge.e2 qp qc).2)]

/-- 6. The clean gadget's run with the first way as partner. -/
def gadgetRunSecond (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (u : Bool) (v : Num4) :
    APFPaper6.TwoWaysGrid.JField :=
  APFSib.Links.tickFirstThrough k l
    (APFPaper6.TwoWaysGrid.madePairF p u (APFPaper6.TwoWaysGrid.pairF (onlyAt p w) (onlyAt p v)))

/-- 6. The clean gadget's raw instrument with the second way carrying. -/
def gadgetRawSecond {S : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S) : RawInst S where
  n := 4
  K := ![r • branchMapSecond (gadgetRunSecond k l p w true) (ahead k p) p true,
    r • branchMapSecond (gadgetRunSecond k l p w true) (behind k p) p false,
    r • branchMapSecond (gadgetRunSecond k l p w false) (ahead k p) p true,
    r • branchMapSecond (gadgetRunSecond k l p w false) (behind k p) p false]
  next := fun _ => s

/-- 6. The x-reading's run with the first way as partner. -/
def xreadRunSecond (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3) (w : Num4) (u : Bool)
    (v : Num4) : APFPaper6.TwoWaysGrid.JField :=
  APFSib.Links.tickFirstThrough k2 l2 (APFSib.Links.tickSecondThrough k1 l1
    (APFPaper6.TwoWaysGrid.madePairF p u (APFPaper6.TwoWaysGrid.pairF (onlyAt p w) (onlyAt p v))))

/-- 6. The x-reading's raw instrument with the second way carrying, in the branch order of xreadRaw. -/
def xreadRawSecond {S : Type} (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3) (w : Num4)
    (r : ℂ) (nxt : V3 → S) : RawInst S where
  n := 8
  K := ![r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w true) (ahead k2 p) (ahead k1 p) true,
    r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w true) (behind k2 p) (ahead k1 p) false,
    r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w true) (ahead k2 p) (behind k1 p) true,
    r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w true) (behind k2 p) (behind k1 p) false,
    r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w false) (ahead k2 p) (ahead k1 p) true,
    r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w false) (behind k2 p) (ahead k1 p) false,
    r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w false) (ahead k2 p) (behind k1 p) true,
    r • branchMapSecond (xreadRunSecond k1 l1 k2 l2 p w false) (behind k2 p) (behind k1 p) false]
  next := ![nxt (ahead k1 p), nxt (ahead k1 p), nxt (behind k1 p), nxt (behind k1 p),
    nxt (ahead k1 p), nxt (ahead k1 p), nxt (behind k1 p), nxt (behind k1 p)]

/-- 7. The partner's weight for the gadget at a situation, twice. -/
def gTotal (s : Sit) : ℝ :=
  2 * (Complex.normSq (APFBridge.cpart true (gadgetCoin s.2.1 s.2.2)) +
    Complex.normSq (APFBridge.cpart false (gadgetCoin s.2.1 s.2.2)))

/-- 7. The clean gadget at a situation. -/
noncomputable def worldGadget (s : Sit) : RawInst Sit :=
  if s.1 then
    gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
      (scale (gTotal s)) s
  else
    gadgetRawSecond (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
      (scale (gTotal s)) s

/-- 7. The x-reading at a situation. -/
noncomputable def worldXread (s : Sit) : RawInst Sit :=
  if s.1 then
    xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
      (fun q => (s.1, s.2.1 + 1, q))
  else
    xreadRawSecond (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
      (fun q => (s.1, s.2.1 + 1, q))

end APFSib.WorldJoin
