/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint
title: One way's words of ticks, makings and the common quarter turn run through any links, the links turned over, and the weight such a word leaves at the origin; the list of six ticks; with one link of count one, the matrices by which six ticks and the word with a making partway act at the origin, each way's words on the joint, the weight the joint leaves where both makings keep it, the corner values and dual pieces at a place, and the one world's actions at a place each read by a making
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 12:06 Pacific: "Does the fix match physics? If so implement and proceed". The author,
 11:06: "lets build a single one that holds all the rules". Def_APFOne_TheMirrorOfAWaysFieldAndOneWaysWordsAtAPlaceWithAndWithoutALink
 (pass 245); Sib's tick through links and her first and second ways' ticks through links; Sib's matrices at a
 place; call 35 (Sib's ruling record of 10:15).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. negLinks L: the links L turned over, each count taken to its negative.
 2. runThrough L l ψ: one way's list of steps run in order, each tick read through the links L on its axis.
 3. recordWeightThrough L l s v: the weight such a list leaves at the origin, read by the making there on side
    s, from v held at the origin alone.
 4. sixTickList: six ticks, along the second, third and first axes, twice.
 5. Fmat and Pmat: the matrices on a way's two parts by which, with one link of count one, six ticks and the
    word with a making partway act at the origin.
 6. sixFirstThrough, sixSecondThrough, partwayFirstThrough, partwaySecondThrough: the same two words by the
    first way and by the second way of the joint, each tick read through the links.
 7. ctxMat c and ctxSide c, for the four contexts of one way: no word then the making with the axis, no word
    then the making against it, six ticks then the making with the axis, the word with a making partway then
    the making with the axis.
 8. oneWordThrough, oneAt, firstWordThrough and secondWordThrough: one way's word for a context, what it leaves
    at the origin with the one link, and each way's word for a context on the joint.
 9. jointRecordWeight L c d J: from the joint J held at the origin, the first way's word for c, then the second
    way's word for d, and the weight left at the origin at the corner both makings keep.
 10. cornerVal x c d: the same corner of four complex numbers at a place, after the two words' matrices.
 11. dualB: four matrices that turn a way's four weights back into the products of its two parts.
 12. atAPlaceWithTheLink: with the link, the one world's actions at a place, each word read by a making there:
     the makings, the tie's makings, the common quarter turn, and each way's six ticks and word with a making
     partway, each followed by a making of that way.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheMirrorOfAWaysFieldAndOneWaysWordsAtAPlaceWithAndWithoutALink
import Definitions.Def_APFOne_TheOneWorldsActionsAtAPlaceEachReadByAMakingThere

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place

namespace APFOne.Mirror

/-- 1. The links turned over. -/
def negLinks (L : APFOne.Quarter.LinksQ) : APFOne.Quarter.LinksQ := fun k q => -L k q

/-- 2. One way's list of steps, each tick read through the links. -/
def runThrough (L : APFOne.Quarter.LinksQ) : List OneStep → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | .tick k :: l, ψ => runThrough L l (tickThrough k (L k) ψ)
  | .make q s :: l, ψ => runThrough L l (APFOne.AtAPlace.makeAt q s ψ)
  | .knock :: l, ψ => runThrough L l (fun p => iTurn (ψ p))

/-- 3. The weight a list through the links leaves at the origin. -/
def recordWeightThrough (L : APFOne.Quarter.LinksQ) (l : List OneStep) (s : Bool) (v : Num4) : ℤ :=
  weight (APFPaper6.MarkWorld.partOn s (runThrough L l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩))

/-- 4. Six ticks. -/
def sixTickList : List OneStep := [.tick 1, .tick 2, .tick 0, .tick 1, .tick 2, .tick 0]

end APFOne.Mirror

namespace APFOne.WithTheLink

/-- 5. Six ticks through the link, at the origin. -/
def Fmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 - 2 * I, -2 + 2 * I], ![2 - 2 * I, 2 - 2 * I]]

/-- 5. The word with a making partway through the link, at the origin. -/
def Pmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 2 * I], ![-2 * I, 2]]

/-- 6. The first way's six ticks through the links. -/
def sixFirstThrough (L : APFOne.Quarter.LinksQ) (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  tickFirstThrough 0 (L 0) (tickFirstThrough 2 (L 2) (tickFirstThrough 1 (L 1) (tickFirstThrough 0 (L 0)
    (tickFirstThrough 2 (L 2) (tickFirstThrough 1 (L 1) Ψ)))))

/-- 6. The second way's six ticks through the links. -/
def sixSecondThrough (L : APFOne.Quarter.LinksQ) (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  tickSecondThrough 0 (L 0) (tickSecondThrough 2 (L 2) (tickSecondThrough 1 (L 1) (tickSecondThrough 0 (L 0)
    (tickSecondThrough 2 (L 2) (tickSecondThrough 1 (L 1) Ψ)))))

/-- 6. The first way's word with a making partway, through the links. -/
def partwayFirstThrough (L : APFOne.Quarter.LinksQ) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.JField :=
  tickFirstThrough 0 (L 0) (tickFirstThrough 2 (L 2) (tickFirstThrough 1 (L 1) (tickFirstThrough 0 (L 0)
    (tickFirstThrough 2 (L 2) (APFPaper6.TwoWaysGrid.madeFirstF ⟨0, 1, 0⟩ true (tickFirstThrough 1 (L 1) Ψ))))))

/-- 6. The second way's word with a making partway, through the links. -/
def partwaySecondThrough (L : APFOne.Quarter.LinksQ) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.JField :=
  tickSecondThrough 0 (L 0) (tickSecondThrough 2 (L 2) (tickSecondThrough 1 (L 1) (tickSecondThrough 0 (L 0)
    (tickSecondThrough 2 (L 2) (APFPaper6.TwoWaysGrid.madeSecondF ⟨0, 1, 0⟩ true (tickSecondThrough 1 (L 1) Ψ))))))

/-- 7. The matrix of one way's word for each of its four contexts. -/
def ctxMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, 1, Fmat, Pmat]

/-- 7. The side kept by the making that closes each context. -/
def ctxSide : Fin 4 → Bool := ![true, false, true, true]

/-- 8. One way's word for each context, through the links. -/
def oneWordThrough (L : APFOne.Quarter.LinksQ) : Fin 4 → (V3 → Num4) → V3 → Num4 :=
  ![id, id, APFOne.Mirror.sixTicksThrough L, APFOne.Mirror.partwayThrough L]

/-- 8. What one way's word for each context leaves at the origin, with one link of count one. -/
def oneAt : Fin 4 → Num4 → Num4 := ![id, id, APFOne.Mirror.fluxNum, APFOne.Mirror.fluxPartNum]

/-- 8. The first way's word for each context. -/
def firstWordThrough (L : APFOne.Quarter.LinksQ) : Fin 4 → APFPaper6.TwoWaysGrid.JField → APFPaper6.TwoWaysGrid.JField :=
  ![id, id, sixFirstThrough L, partwayFirstThrough L]

/-- 8. The second way's word for each context. -/
def secondWordThrough (L : APFOne.Quarter.LinksQ) : Fin 4 → APFPaper6.TwoWaysGrid.JField → APFPaper6.TwoWaysGrid.JField :=
  ![id, id, sixSecondThrough L, partwaySecondThrough L]

/-- 9. The weight the joint leaves at the origin at the corner both makings keep. -/
def jointRecordWeight (L : APFOne.Quarter.LinksQ) (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) : ℝ :=
  Complex.normSq (toC (secondWordThrough L d (firstWordThrough L c
    (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) (ix (ctxSide c), ix (ctxSide d)))

/-- 10. The corner kept by both makings, after both words' matrices. -/
def cornerVal (x : Ix → ℂ) (c d : Fin 4) : ℂ :=
  ((secondM (ctxMat d) * firstM (ctxMat c)) *ᵥ x) (ix (ctxSide c), ix (ctxSide d))

/-- 11. Four matrices that turn a way's four weights back into the products of its parts. -/
noncomputable def dualB : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.of ![![1, 1 / 2 + I / 2], ![1 / 2 - I / 2, 0]], Matrix.of ![![0, 1 / 2 + I / 2], ![1 / 2 - I / 2, 1]],
    Matrix.of ![![0, -1 / 16], ![-1 / 16, 0]], Matrix.of ![![0, -I / 8], ![I / 8, 0]]]

/-- 12. With the link, the one world's actions at a place, each word read by a making there. -/
def atAPlaceWithTheLink : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ (∃ u, M = pairM u) ∨ M = quarterM ∨
    (∃ s, M = makingM true s * firstM Fmat) ∨ (∃ s, M = makingM false s * secondM Fmat) ∨
    (∃ s, M = makingM true s * firstM Pmat) ∨ (∃ s, M = makingM false s * secondM Pmat)}

end APFOne.WithTheLink
