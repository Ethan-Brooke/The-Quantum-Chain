/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave
title: The joint under the tube form. The matrices by which six ticks and the word with a making partway act at a place of each of the four classes; a value chosen by a place's class; the four contexts of one way at any place, their matrices, their closing sides and their words; both ways' words run on a joint field; the weights one way and the joint leave at any place; the corner after two ways' matrices; and the one world's actions at any place, each word read by a making there
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 14:58 Pacific: "Proceed", of this seat's split for Amendment C's step 2 (MSG_085,
 14:55): this seat types the joint under the tube form and K2's clauses at each class; 15:28: "Ok, back to work".
 Amendment C to THE ONE PLAN, steps 2 and 3. Ruling of call 35 (a word's action at a place is the word followed by
 a making there). This seat's script of pass 248 (the matrices at each class).
 Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace (pass 249);
 Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint (pass 246).
status: SUPPLIED definition. Nothing is derived from the inputs. The eight matrices are written out here; that the
 world's words act by them is a theorem of the companion file.
statement: in words.
 1. F00, F10, F01 and F11: the matrices of six ticks at the class places (0, 0, 0), (1, 0, 0), (0, 1, 0) and
    (1, 1, 0). P00, P10, P01 and P11: the matrices there of the word with a making partway.
 2. byClass a b c d p: a when the first two coordinates of p are both even, b when only the first is odd, c when
    only the second is odd, and d when both are odd.
 3. sixMat p and partMat p: the matrices of p's class.
 4. ctxMatAt p: the matrices of one way's four contexts at p: nothing, nothing, six ticks, the word with a making
    partway. ctxSideAt p: the side kept by the making that closes each: with, against, with where the first
    coordinate of p is odd and against where it is even, and with. wordsAt p: the four lists of steps.
 5. runFirst L l and runSecond L l: one way's list of steps run on a joint field, through the links L, by the first
    way and by the second.
 6. oneWeightAt L p c v: the weight one way's word of context c leaves at p, read by the making that closes c,
    from v held at p alone.
 7. jointWeightAt L p c d J: the weight the joint leaves with both ways at p, read at the corner both closing
    makings keep, after the first way's word of context c and the second way's word of context d, from J held
    with both ways at p alone.
 8. cornerOf A side x c d: the corner kept by the two closing makings, after both ways' matrices.
 9. atAPlaceTube p: the one world's actions at p, each word read by a making there: the makings, the tie's
    makings, the common quarter turn, and each way's six ticks and word with a making partway, each read by that
    way's making on either side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm

namespace APFOne.TubeJoint

/-- 1. Six ticks at the class place (0, 0, 0). -/
def F00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-4 * I, 0], ![2 + 2 * I, -2 - 2 * I]]
/-- 1. Six ticks at (1, 0, 0). -/
def F10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 - 2 * I, -2 + 2 * I], ![0, -4 * I]]
/-- 1. Six ticks at (0, 1, 0). -/
def F01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-4 * I, 0], ![-2 + 2 * I, 2 - 2 * I]]
/-- 1. Six ticks at (1, 1, 0). -/
def F11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-2 - 2 * I, 2 + 2 * I], ![0, -4 * I]]
/-- 1. The word with a making partway, at (0, 0, 0). -/
def P00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-2 * I, 2], ![2 * I, -2]]
/-- 1. The word with a making partway, at (1, 0, 0). -/
def P10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 2 * I], ![-2, -2 * I]]
/-- 1. The word with a making partway, at (0, 1, 0). -/
def P01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-2 * I, 2], ![-2, -2 * I]]
/-- 1. The word with a making partway, at (1, 1, 0). -/
def P11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-2 * I, 2], ![-2, -2 * I]]

/-- 2. A value chosen by a place's class. -/
def byClass {α : Type} (a b c d : α) (p : V3) : α :=
  if p.x % 2 = 0 then (if p.y % 2 = 0 then a else c) else (if p.y % 2 = 0 then b else d)

/-- 3. Six ticks at a place's class. -/
def sixMat (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass F00 F10 F01 F11 p

/-- 3. The word with a making partway at a place's class. -/
def partMat (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass P00 P10 P01 P11 p

/-- 4. The matrices of one way's four contexts at a place. -/
def ctxMatAt (p : V3) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, 1, sixMat p, partMat p]

/-- 4. The side kept by the making that closes each context. -/
def ctxSideAt (p : V3) : Fin 4 → Bool := ![true, false, decide (p.x % 2 = 1), true]

/-- 4. One way's four lists of steps at a place. -/
def wordsAt (p : V3) : Fin 4 → List OneStep := ![[], [], sixTickList, partwayAt p]

/-- 5. One way's list of steps run on a joint field by the first way. -/
def runFirst (L : APFOne.Quarter.LinksQ) : List OneStep → APFPaper6.TwoWaysGrid.JField → APFPaper6.TwoWaysGrid.JField
  | [], Ψ => Ψ
  | .tick k :: l, Ψ => runFirst L l (tickFirstThrough k (L k) Ψ)
  | .make q s :: l, Ψ => runFirst L l (APFPaper6.TwoWaysGrid.madeFirstF q s Ψ)
  | .knock :: l, Ψ => runFirst L l (turnFirstAtEach (fun _ => 1) Ψ)

/-- 5. One way's list of steps run on a joint field by the second way. -/
def runSecond (L : APFOne.Quarter.LinksQ) : List OneStep → APFPaper6.TwoWaysGrid.JField → APFPaper6.TwoWaysGrid.JField
  | [], Ψ => Ψ
  | .tick k :: l, Ψ => runSecond L l (tickSecondThrough k (L k) Ψ)
  | .make q s :: l, Ψ => runSecond L l (APFPaper6.TwoWaysGrid.madeSecondF q s Ψ)
  | .knock :: l, Ψ => runSecond L l (turnSecondAtEach (fun _ => 1) Ψ)

/-- 6. The weight one way's word of a context leaves at a place. -/
def oneWeightAt (L : APFOne.Quarter.LinksQ) (p : V3) (c : Fin 4) (v : Num4) : ℤ :=
  weight (APFPaper6.MarkWorld.partOn (ctxSideAt p c) (runThrough L (wordsAt p c) (onlyAt p v) p))

/-- 7. The weight the joint leaves with both ways at a place, at the corner both closing makings keep. -/
def jointWeightAt (L : APFOne.Quarter.LinksQ) (p : V3) (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) : ℝ :=
  Complex.normSq (toC (runSecond L (wordsAt p d) (runFirst L (wordsAt p c)
    (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p) (ix (ctxSideAt p c), ix (ctxSideAt p d)))

/-- 8. The corner kept by the two closing makings, after both ways' matrices. -/
def cornerOf (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (side : Fin 4 → Bool) (x : Ix → ℂ) (c d : Fin 4) : ℂ :=
  ((secondM (A d) * firstM (A c)) *ᵥ x) (ix (side c), ix (side d))

/-- 9. The one world's actions at a place under the tube form, each word read by a making there. -/
def atAPlaceTube (p : V3) : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ (∃ u, M = pairM u) ∨ M = quarterM ∨
    (∃ s, M = makingM true s * firstM (sixMat p)) ∨ (∃ s, M = makingM false s * secondM (sixMat p)) ∨
    (∃ s, M = makingM true s * firstM (partMat p)) ∨ (∃ s, M = makingM false s * secondM (partMat p))}

end APFOne.TubeJoint
