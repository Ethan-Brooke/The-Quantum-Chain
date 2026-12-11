/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_TheOneWorldsWeakGadgetAtEverySituationThePartnerHeldRawInAnUnbalancedCoinFromTheWorldsOwnWordsWithWeightsOneToTwo
title: The one world's weak gadget at every situation: the clean gadget with the partner held raw in an unbalanced
 coin, its two parts' weights one to two, from the world's own word of ticks from a unit number, moved from the coin's
 class to the place; the partner's next axis after that word; and the raw instrument at a situation, either way
 carrying
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 15:02 Pacific: "You're on the right track with your hint follow that
 thread. Keep pulling it. It's about the raw states of the occupant." This seat's MSG_246 (14:56): the clean gadget
 with an unbalanced coin is a genuine weak reading. Calls 68 and 69 (ii), as for the clean gadget. The coin starts here
 were found by a model of the tick rule outside Lean and are checked in Lean by the theorem file drawn with this one.
 The clean gadget's raw instrument and its second-way form (rows 153 and 154).
status: SUPPLIED definitions. Every operator is the world's run read; the partner's start is a choice under call 69
 (ii).
statement: in words.
 1. wStart c x y and wLen c: the start (place and unit number) and the length of the word of ticks from context c
    whose number at the class place (x, y, 0) has parts of weights one and two: six ticks from context 0, seven from
    context 1, five from context 2.
 2. wClass c x y: the number that word leaves at the class place; weakCoin c p: the number the same word from that
    start moved by p less its class place leaves at p.
 3. wAxis c: the partner's next axis after its word: 1, 0, 2 from contexts 0, 1, 2.
 4. wTotal s: twice the weight of the weak coin at s.
 5. worldWeak s: at s = (way, context, place), with the carrying way as in s.1, the clean gadget with the partner
    holding weakCoin and ticking along wAxis through the tube form's links, scaled by one over the square root of
    wTotal s, ending at s.
note: The partner starts in the carrier's context. Its coin is a superposition of its two sides whose weights differ,
 so reading it leaves the carrier's two sides weighed one to two, neither side taken. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOneWorldsCleanGadgetAndXReadingAtEverySituationThePartnersCoinThereFromTheWorldsOwnWordsMovedFromItsClassAndTheScales

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin

namespace APFSib.WeakGadget

/-- 1. The start of the word from context c for the class place (x, y, 0). -/
def wStart (c : Fin 3) (x y : ℤ) : V3 × Num4 :=
  if c = 0 then
    (if x = 0 then (if y = 0 then (⟨0, 0, -2⟩, APFBridge.e2) else (⟨0, 1, -2⟩, APFBridge.e2))
     else (if y = 0 then (⟨1, 0, -2⟩, APFBridge.e1) else (⟨1, 1, -2⟩, APFBridge.e1)))
  else if c = 1 then
    (if x = 0 then (if y = 0 then (⟨2, 0, -1⟩, APFBridge.e1) else (⟨2, 1, -1⟩, APFBridge.e1))
     else (if y = 0 then (⟨-1, 0, -1⟩, APFBridge.e1) else (⟨-1, 1, -1⟩, APFBridge.e1)))
  else
    (if x = 0 then (if y = 0 then (⟨0, 0, -1⟩, APFBridge.e2) else (⟨0, 1, -1⟩, APFBridge.e2))
     else (if y = 0 then (⟨1, 0, -1⟩, APFBridge.e2) else (⟨1, 1, -1⟩, APFBridge.e2)))

/-- 1. The length of the word from context c. -/
def wLen (c : Fin 3) : ℕ := if c = 0 then 6 else if c = 1 then 7 else 5

/-- 2. The weak coin at the class place (x, y, 0). -/
def wClass (c : Fin 3) (x y : ℤ) : Num4 :=
  APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c (wLen c)).map APFOne.Mirror.OneStep.tick)
    (onlyAt (wStart c x y).1 (wStart c x y).2) ⟨x, y, 0⟩

/-- 2. The weak coin at p: the word moved from p's class to p. -/
def weakCoin (c : Fin 3) (p : V3) : Num4 :=
  APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c (wLen c)).map APFOne.Mirror.OneStep.tick)
    (onlyAt (APFOne.TubeForm.vadd (wStart c (p.x % 2) (p.y % 2)).1 (shiftOf p)) (wStart c (p.x % 2) (p.y % 2)).2) p

/-- 3. The partner's next axis after its word. -/
def wAxis (c : Fin 3) : Fin 3 := if c = 0 then 1 else if c = 1 then 0 else 2

/-- 4. Twice the weight of the weak coin at a situation. -/
def wTotal (s : Sit) : ℝ :=
  2 * (Complex.normSq (APFBridge.cpart true (weakCoin s.2.1 s.2.2)) +
    Complex.normSq (APFBridge.cpart false (weakCoin s.2.1 s.2.2)))

/-- 5. The weak gadget at a situation. -/
noncomputable def worldWeak (s : Sit) : RawInst Sit :=
  if s.1 then
    gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
      (scale (wTotal s)) s
  else
    gadgetRawSecond (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
      (scale (wTotal s)) s

end APFSib.WeakGadget
