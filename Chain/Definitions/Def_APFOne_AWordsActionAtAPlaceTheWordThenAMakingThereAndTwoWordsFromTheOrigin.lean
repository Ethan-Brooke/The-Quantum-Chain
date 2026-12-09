/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin
title: A word's action at a place, as ruled in call 35: what is held there alone, then the word, then a making there; two words of one way from the origin, six ticks alone and six ticks with a making partway; the matrix of the second's action; the same two words for each way of the joint; and the one world's actions at a place under call 35
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 10:13 Pacific: "yes, a word's action at a place" means the word followed by a
 making at that place. proceed." (RULING_call_35_..._2026-11-27). Sib's pointer of 10:06 (MSG_065) for the two
 words. Def_APFPaper6_MarksOnTheGrid (tickField, onlyAt), Def_APFPaper6_TwoWaysOnTheGrid (tickFirst,
 tickSecond, madeFirstF, madeSecondF), Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt.
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. makeAt q s ψ: one way's making at place q on side s: what is held at q on that side, nought elsewhere.
 2. ticksAlone ψ: six ticks of one way, along the axes the one world's contexts give from the first: the
    second, the third, the first, and again.
 3. makingPartway ψ: one tick along the second axis, the making at the place one along it on the side with
    the axis, then five ticks along the third, first, second, third and first axes.
 4. actionAt p s W v: call 35's action of the word W at place p: v held at p alone, then W, then the making
    at p on side s.
 5. Anum v: the action at the origin of the word with a making partway, as a number: with a + ib the part
    with the axis and c + id the part against it, it gives -2i(a + ib) + 2(c + id) with the axis and
    -2(a + ib) - 2i(c + id) against it.
 6. Amat: that action's matrix on the two parts.
 7. jointPartwayFirst Ψ and jointPartwaySecond Ψ: the word with a making partway, by the first way and by the
    second way of the joint.
 8. atAPlaceUnderCall35: the matrices of the one world's actions at a place under call 35: each way's
    makings, the tie's makings, the common quarter turn, and each way's action of the word with a making
    partway.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place

namespace APFOne.AtAPlace

/-- 1. One way's making at place `q` on side `s`. -/
def makeAt (q : V3) (s : Bool) (ψ : V3 → Num4) : V3 → Num4 := onlyAt q (APFPaper6.MarkWorld.partOn s (ψ q))

/-- 2. Six ticks of one way, along the second, third and first axes, twice. -/
def ticksAlone (ψ : V3 → Num4) : V3 → Num4 :=
  tickField 0 (tickField 2 (tickField 1 (tickField 0 (tickField 2 (tickField 1 ψ)))))

/-- 3. One tick, the making at the place one along the second axis on the side with the axis, five ticks. -/
def makingPartway (ψ : V3 → Num4) : V3 → Num4 :=
  tickField 0 (tickField 2 (tickField 1 (tickField 0 (tickField 2 (makeAt ⟨0, 1, 0⟩ true (tickField 1 ψ))))))

/-- 4. Call 35: the action of `W` at `p`, read by the making there on side `s`. -/
def actionAt (p : V3) (s : Bool) (W : (V3 → Num4) → V3 → Num4) (v : Num4) : Num4 :=
  APFPaper6.MarkWorld.partOn s (W (onlyAt p v) p)

/-- 5. The action at the origin of the word with a making partway. -/
def Anum (v : Num4) : Num4 := ⟨2 * v.x + 2 * v.y, -2 * v.r + 2 * v.z, -2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y⟩

/-- 6. Its matrix on the two parts. -/
def Amat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-2 * I, 2], ![-2, -2 * I]]

/-- 7. The word with a making partway, by the first way of the joint. -/
def jointPartwayFirst (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  APFPaper6.TwoWaysGrid.tickFirst 0 (APFPaper6.TwoWaysGrid.tickFirst 2 (APFPaper6.TwoWaysGrid.tickFirst 1
    (APFPaper6.TwoWaysGrid.tickFirst 0 (APFPaper6.TwoWaysGrid.tickFirst 2
      (APFPaper6.TwoWaysGrid.madeFirstF ⟨0, 1, 0⟩ true (APFPaper6.TwoWaysGrid.tickFirst 1 Ψ))))))

/-- The same by the second way. -/
def jointPartwaySecond (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  APFPaper6.TwoWaysGrid.tickSecond 0 (APFPaper6.TwoWaysGrid.tickSecond 2 (APFPaper6.TwoWaysGrid.tickSecond 1
    (APFPaper6.TwoWaysGrid.tickSecond 0 (APFPaper6.TwoWaysGrid.tickSecond 2
      (APFPaper6.TwoWaysGrid.madeSecondF ⟨0, 1, 0⟩ true (APFPaper6.TwoWaysGrid.tickSecond 1 Ψ))))))

/-- 8. The one world's actions at a place under call 35. -/
def atAPlaceUnderCall35 : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ (∃ u, M = pairM u) ∨ M = quarterM ∨ M = firstM Amat ∨ M = secondM Amat}

end APFOne.AtAPlace
